import ctypes
import datetime
import subprocess
import sys
import unittest
from ctypes import wintypes
from types import SimpleNamespace
from unittest.mock import Mock, patch

import build


class ReplayChecks(unittest.TestCase):
    def test_import_all_records_the_dependency(self):
        source = 'module\nimport all StepMachines.Prog.CountNet\npublic import Mathlib\n'
        self.assertEqual(build.IMPORT.findall(source), ['StepMachines.Prog.CountNet', 'Mathlib'])

    def test_stale_watchdog_stops_the_runner(self):
        old = datetime.datetime.now() - datetime.timedelta(seconds=121)
        with patch.object(build, 'WATCHDOG', Mock(**{'read_text.return_value': str(old)})):
            with self.assertRaisesRegex(SystemExit, '120-second window'):
                build.require_resources()

    def test_watchdog_rewrite_is_retried_before_launch(self):
        watchdog = Mock(**{'read_text.side_effect': ['', str(datetime.datetime.now())]})
        with (patch.object(build, 'WATCHDOG', watchdog),
              patch('shutil.disk_usage', return_value=SimpleNamespace(free=build.FREE_SPACE_FLOOR)),
              patch('time.sleep') as delay):
            build.require_resources()
        delay.assert_called_once_with(0.1)
        self.assertEqual(watchdog.read_text.call_count, 2)

    def test_low_disk_stops_the_runner(self):
        watchdog = Mock(**{'read_text.return_value': str(datetime.datetime.now())})
        with (patch.object(build, 'WATCHDOG', watchdog),
              patch('shutil.disk_usage', return_value=SimpleNamespace(free=5 << 30))):
            with self.assertRaisesRegex(SystemExit, 'free bytes'):
                build.require_resources()

    def test_compiler_output_normalizes_windows_line_endings(self):
        script = "import sys; sys.stdout.buffer.write(b'first\\r\\nsecond\\r\\n')"
        with patch.object(build, 'require_resources'):
            result = build.run_checked([sys.executable, '-c', script], 5)
        self.assertEqual(result.stdout, 'first\nsecond\n')

    def test_forced_runner_exit_terminates_its_child(self):
        script = """
import subprocess
import sys
from windows_job import contain_process_tree
contain_process_tree()
child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(20)'])
print(child.pid, flush=True)
child.wait(timeout=25)
"""
        kernel = ctypes.WinDLL('kernel32', use_last_error=True)
        kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        kernel.OpenProcess.restype = wintypes.HANDLE
        kernel.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        kernel.WaitForSingleObject.restype = wintypes.DWORD
        kernel.CloseHandle.argtypes = [wintypes.HANDLE]
        with subprocess.Popen([sys.executable, '-c', script], cwd=build.PRIVATE,
                              stdout=subprocess.PIPE, text=True) as runner:
            handle = None
            try:
                child = int(runner.stdout.readline())
                synchronize = 0x00100000
                handle = kernel.OpenProcess(synchronize, False, child)
                self.assertTrue(handle)
                runner.terminate()
                runner.wait(timeout=5)
                self.assertEqual(kernel.WaitForSingleObject(handle, 5000), 0)
            finally:
                runner.kill()
                if handle:
                    kernel.CloseHandle(handle)


if __name__ == '__main__':
    unittest.main()
