from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from graphlib import TopologicalSorter
from pathlib import Path

from windows_job import contain_process_tree

ROOT = Path(__file__).resolve().parents[1]
PRIVATE = ROOT / '.counting'
UPSTREAM = ROOT / '.upstream-counting' / 'eth'
PORT = PRIVATE / 'port'
OUTPUT = PRIVATE / 'lib'
WATCHDOG = ROOT.parents[1] / '.watchdog/heartbeat'
LEAN = Path(os.environ['USERPROFILE']) / '.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'

SOURCE_REVISION = '16a5ce41304fcdaea4e0be7c132e1c361dc26da5'
ARCHIVE_HASH = '1da67a2aff7f59a1b1489d1b18ff1079671dc70c11d9dfa93c39988fafa421ac'
MATHLIB_REVISION = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
LEAN_REVISION = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
LEAN_OPTIONS = ['--threads=1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                '-Dpp.unicode.fun=true', '-Dexponentiation.threshold=2048']
ENTRY_POINTS = {
    'CountedInstance.Main': 'CountedInstance.theRecursionMeetsTheHypothesis',
    'CountedRecursion.Main': 'ExplicitCost.recursionSolves',
    'ExplicitCost.GroupingLemma': 'ExplicitCost.groupingExplicit',
    'ExplicitCost.GroupingPoly': 'ExplicitCost.groupingPoly',
    'GeneralPieces.Num.PartA': 'GeneralPieces.PartA.K_lt_le',
}
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FREE_SPACE_FLOOR = (5 << 30) + 25_000_000
MODULE_TIMEOUT = 900
DERIVATIVE_PORT = {
    'Borel': ('125465bdfc9351ae76165ee7e94b0cdbe9002a3f760e4ab4fac0b61344ff559e', 11),
    'Bra': ('216bb98423620a2dc92ebd611ee148af16f5b2d2fb20bbdb65ab9956ac3a6941', 2),
    'Coeff': ('444b3436008459d6a789d7387754b30d54f51ef667a679449b847d3c3cfb7983', 1),
    'Normal': ('684c1c0e05e5d6d4a25af5e147e915fae914b461ea8eed86097828cad47da285', 21),
    'NormalL': ('358f9da30d5be044e0063a4a9bad5a2fe6d7df535e43e12b8770fc715f55ea27', 2),
    'PDeriv': ('bad78f9a808a1326559930eef508d6b9892f7358e7414b332b7e8bcbbca342e8', 20),
    'Y': ('db92f6c1f3d88453561c0de098703e2ba2fdd0e258fa2fe0c7168f64d5bcc894', 8),
    'Y2': ('e79cd644ca83e75e84621a1f7f4247c45670fb1705ccb61927f7d6a9a4ae013b', 11),
    'YY': ('05c28be1a36822eae36c4aba06746cd68bcf8e8db7e684f16334e64530231d4d', 3),
}
PRODUCT_PORT = {
    'ClauseBound.Alg.Level': ('4f81200d7d7afa06b6262b94b304c77272baacd443d2563001d045445ffee470', 3),
    'ClauseBound.Grid.Size': ('6020126e9d4dd0c914a3e2096da4c726f36d9a70b7bec0dfda531d8b5c9b73bf', 2),
    'CountedRecursion.CliqueReads': ('1cae574d8282bf369cc47eeccfdcc77424b9d84fa864587fa74cb75c918160d5', 3),
    'CountedRecursion.PatternIs': ('7f2b23c0ff5a41b366bbcecceba6b466ab875c92f016eb6abad6e2100e629dfd', 1),
    'ExplicitCost.GroupingCall': ('2a257a05d873a0c72336a285d2550c96d9c8316a547e8a3411e0253d76de74ca', 1),
    'GeneralPieces.Group.Lemma': ('30f67fdcc8197495627ae0391f4083d0108977b5b9380e4095e96795f6e0fa0d', 1),
    'Groundwork.Grid.Size': ('5fdc8ac5f57b65e3ea8bb74807bf048b56a7ea2c0135f56c578bc4c130705fa1', 2),
    'PaddedDescent.Col.Colouring': ('ef7cc38cd19afc746e80319b30988095d451f5d83f67a75d7c7d463d255ca6a1', 1),
    'Printed.GroupingEntry': ('8e535824a4206caafcd467fdf10d09dd464c969b9ff101319fa72b485191a9eb', 2),
    'StepMachines.Prog.GridLoop': ('583d25f4b191778710955969a37998f8555ad0691e8216f04e2cfdea67eb1d61', 3),
}
PRODUCT_ONE_PORT = {
    'ClauseBound.ParityChecks.Approx': ('912b0ad5ed4523a581b05ccadfbfb54a7d3fa4afc2a789412ccfb54eefd0e2e6', 1),
    'Eight.SecCrossing_Fact': ('dd16f6160016a3fafc6eab359e0e84078958fdd3f1b371ae14fe35ffc185f1ab', 1),
    'Eight.SecCrossing_PiecesAC': ('8c4e4446d5d7db62dcf2916f086ebce170c065fc89972bf8e89ce9fc45b6a573', 1),
    'Groundwork.Cross.Bit': ('eaf29a3403e18fddd13878760bde32462c1a9559597ebf9c34fe58d1b2799853', 1),
}
TM_CODE_PORT = {
    'ToTuring.Closure.Cases': ('ab50ad6a5c0f27ae7b505f62bbfad7b264983d8d6f8b1188b057879a4e364e15', 20),
}
EXACT_PORT = {
    'AppHalfPiecesStatement': (
        '92984acebeb2f2b82b38eadaebe733bb27583e00bb9ee9e11ba0dfe20b409514',
        (
            ('coeff (Multiset.toFinsupp μ) f', 'f.coeff (Multiset.toFinsupp μ)'),
            ('coeff m a', 'a.coeff m'),
            ('coeff m f', 'f.coeff m'),
            ('coeff 0 (op a (-(h : ℤ)) b)', '(op a (-(h : ℤ)) b).coeff 0'),
        ),
    ),
    'ClauseBound.Alg.CertLevel': (
        'f2a5bea3693262ed2f387c4cf610d74067cfb5a5d6341738cc40e5926d456e84',
        (('intro q r hq hr\n    fun_prop',
          'intro q r hq hr\n'
          '    exact PolyT.ite\' (PolyT.decide_leZ (PolyT.const 0) ha) (PolyT.natCast hq)\n'
          '      (PolyT.ite\' (PolyT.decide_eq hb (PolyT.const 0)) (PolyT.const 0)\n'
          '        (PolyT.negZ (PolyT.natCast (PolyT.add hr (PolyT.const 1)))))'),),
    ),
    'ClauseBound.Alg.Decode': (
        'f8d65cc8d915054c405afee41d1b60f6f16776d0d3dbf5898cf79e215c9205c7',
        (('PolyT.take (by fun_prop) hr',
          'PolyT.take (PolyT.div (PolyT.length hb) (PolyT.mul hk\' hw)) hr'),),
    ),
    'ClauseBound.Inst.CertHalfPart': (
        '38d378cdba50130d0446ab64b135d57abea15a1a4abb2bf6824c76f8faabf9ec',
        (('unfold pzF; fun_prop',
          'unfold pzF\n  exact PolyT.ite\' (PolyT.decide_leZ (PolyT.const 0) hE)\n'
          '    (PolyT.getD hT (PolyT.toNat hE) (PolyT.const 0)) (PolyT.const 0)'),),
    ),
    'ClauseBound.Inst.CertHalfTab': (
        '076c433b191a2df2cba92d1cca3fb7de616101bb8095428dcc7f0569547d8d9c',
        (
            ('unfold betF; fun_prop',
             'unfold betF\n  exact PolyT.ite\' (PolyT.decide_eq hr (PolyT.const 0)) '
             '(PolyT.const 0) (by fun_prop)'),
            ('tab_polyT (f := fun _ π σ => if π = σ then 1 else 0) hf (by fun_prop)',
             'tab_polyT (f := fun _ π σ => if π = σ then 1 else 0) hf\n'
             '    (PolyT.ite\' (PolyT.decide_eq PolyT.id\'.snd.fst PolyT.id\'.snd.snd)\n'
             '      (PolyT.const 1) (PolyT.const 0))'),
            ('unfold topF; fun_prop',
             'unfold topF\n'
             '  exact PolyT.ite\' (PolyT.decide_eq hr '
             '(PolyT.subZ (PolyT.natCast (PolyT.sum hπ)) (PolyT.natCast (PolyT.sum hσ))))\n'
             '    (PolyT.mulZ (sgnZ_polyT (PolyT.natCast hi)) hs) (PolyT.const 0)'),
        ),
    ),
    'ClauseBound.Part.Lower': (
        '72cb0c3037ed30aa67f83ce2d38b3319408080a3d1ac51bf6ce2faef2bbf8494',
        (('public import ClauseBound.Part.Rec',
          'public import ClauseBound.Part.Rec\nimport Mathlib.Analysis.PSeries'),),
    ),
    'Eight.SecCrossing_Cert': (
        '5baf35c41d1effe5e73b83232baae068153c78dc7e5e57f5a21f1ab3ca48d9f8',
        (('(PolyT.ite\' (by fun_prop) (PolyT.const 1) (PolyT.const 0))',
          '(PolyT.ite\' (PolyT.decide_eq (PolyT.append (by fun_prop) (by fun_prop))\n'
          '      (by fun_prop)) (PolyT.const 1) (PolyT.const 0))'),),
    ),
    'ExplicitCost.SameRuns': (
        'b40616c2a023f7c6561faaf248aac55c14dedfbed1eac357722eb1fe725a7613',
        (('theorem entrySameRuns : EntrySameRuns := fun K g _ _ _ _ _ _ _ _ h => '
          '(mirrors_entryData K g).runs h',
          'theorem entrySameRuns : EntrySameRuns := by\n'
          '  intro K g O c x q own S L b h\n'
          '  change entryData.Runs O (widen K g ((c, x), q)) own L '
          '(S + 4 * (2 * K + 2 * g + 2)) b\n'
          '  exact (mirrors_entryData K g).runs (O := O) (a := ((c, x), q)) '
          '(own := own) (S := S) (L := L) (b := b) h'),),
    ),
    'GeneralPieces.DefGenPieces.MayAssume': (
        '65fa2fb418b3d1fe3781557ebfe5e0d32c42e45a5e2f6b4fda6d56fcb2feb139',
        (('time_top := by unfold trimV; dsimp only; fun_prop',
          'time_top := by\n'
          '      unfold trimV\n'
          '      dsimp only\n'
          '      exact PolyT.cond\' hlong\n'
          '        (PolyT.ite\' (PolyT.decide_eq (PolyT.append (by fun_prop) (by fun_prop)) '
          '(by fun_prop))\n'
          '          (PolyT.const 1) (PolyT.const 0))\n'
          '        (PolyT.comp (g := fun q : PQ => (q.1, (0, q.2.1.2), q.2.2)) ht '
          '(by fun_prop))'),),
    ),
    'GeneralPieces.GenF.Bra': (
        DERIVATIVE_PORT['Bra'][0],
        (
            ('MvPolynomial.coeff (Multiset.toFinsupp σ) (f.coeff y)',
             '(f.coeff y).coeff (Multiset.toFinsupp σ)'),
            ('MvPolynomial.coeff m p ≠ 0', 'p.coeff m ≠ 0'),
            ('MvPolynomial.coeff m (p * q)', '(p * q).coeff m'),
            ('MvPolynomial.coeff (Finsupp.single l 1) p', 'p.coeff (Finsupp.single l 1)'),
            ('MvPolynomial.coeff (m - Finsupp.single l 1) q',
             'q.coeff (m - Finsupp.single l 1)'),
            ('MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q', 'p.coeff x.1 * q.coeff x.2'),
            ('MvPolynomial.coeff m (g.coeff y)', '(g.coeff y).coeff m'),
            ('MvPolynomial.coeff (Finsupp.single l 1) (MvPolynomial.X k : Vu)',
             '(MvPolynomial.X k : Vu).coeff (Finsupp.single l 1)'),
            ('MvPolynomial.coeff m (MvPolynomial.C c * MvPolynomial.X k : Vu)',
             '(MvPolynomial.C c * MvPolynomial.X k : Vu).coeff m'),
            ('theorem coeff_emb', 'private theorem coeff_zero_vu (m : ℕ →₀ ℕ) :\n'
                                  '    (0 : Vu).coeff m = 0 := by simp\n\n'
                                  'theorem coeff_emb'),
            ('MvPolynomial.coeff_zero', 'coeff_zero_vu', 8),
        ),
    ),
    'GeneralPieces.GenF.Y2': (
        DERIVATIVE_PORT['Y2'][0],
        (('MvPolynomial.coeff (Multiset.toFinsupp σ) p', 'p.coeff (Multiset.toFinsupp σ)'),),
    ),
    'GeneralPieces.GenF.YY': (
        DERIVATIVE_PORT['YY'][0],
        (
            ('MvPolynomial.coeff m p *', 'p.coeff m *'),
            ('(MvPolynomial.coeff m p)', '(p.coeff m)'),
            ('MvPolynomial.coeff m p •', 'p.coeff m •'),
            ('MvPolynomial.coeff m (g.coeff y)', '(g.coeff y).coeff m'),
            ('MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) =\n',
             '(g.coeff y).coeff (Multiset.toFinsupp τ) =\n'),
            ('MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) *',
             '(g.coeff y).coeff (Multiset.toFinsupp τ) *'),
            ('MvPolynomial.coeff (Multiset.toFinsupp τ) (g.coeff y) = 0',
             '(g.coeff y).coeff (Multiset.toFinsupp τ) = 0'),
        ),
    ),
    'GeneralPieces.Half.List': (
        '09535d68d96402b196750f3e1454b03c4f58d40476a792f97a32be75baa05799',
        (('coeff_add', 'MvPolynomial.coeff_add'),),
    ),
    'GeneralPieces.Ring.Basic': (
        'e4e7d9eb373a5e7938d32a47b71e03ac33a812d80515d70f5b4c8b8d07e28861',
        (
            ('exact absurd (coeff_zero _) hμ', 'exact False.elim (hμ (by simp [coef]))'),
            ('have h0 : coef π (0 : V) = 0 := coeff_zero _',
             'have h0 : coef π (0 : V) = 0 := by simp [coef]'),
            ('coeff d f', 'f.coeff d'),
            ('coeff 0 f', 'f.coeff 0'),
        ),
    ),
    'GeneralPieces.Ring.LemmaQ': (
        '7cd6ea839e34d3063811e41434589cdda3841c42dc49e1325a65eed94d00352f',
        (('= 0 := coeff_zero _', '= 0 := by simp [coef]'),
         ('coeff_add', 'MvPolynomial.coeff_add', 3)),
    ),
    'GeneralPieces.Ring.Op': (
        '8edf1f94ff0f53f8de8049e9ce23fe4b9d129035deebd74c28e584a165ded752',
        (('coeff_add', 'MvPolynomial.coeff_add'),),
    ),
    'GeneralPieces.Ring.OpFacts': (
        '5b738677f214906096be364cc3b2c27ba48a1f2b0e716af8f171127b6efa91ce',
        (('coeff m a', 'a.coeff m'), ('coeff_add', 'MvPolynomial.coeff_add', 2)),
    ),
    'GeneralPieces.Ring.Pieces': (
        'dc93503bf2bab3d9a250cfb7869600e56035ee66189bbd9d3c8fa8289eb8e870',
        (('coeff_add', 'MvPolynomial.coeff_add'),),
    ),
    'GeneralPieces.Ring.Sizes': (
        'd18bd311ba1217b8acb1e086ba0388204c32f3d4a3e64ff0b0741f1a0dbf966f',
        (('coeff m a', 'a.coeff m', 6), ("coeff m' b", "b.coeff m'", 2),
         ('coeff m (angle h i a)', '(angle h i a).coeff m'),
         ('coeff_add', 'MvPolynomial.coeff_add')),
    ),
    'PaddedDescent.Col.Colouring': (
        'ef7cc38cd19afc746e80319b30988095d451f5d83f67a75d7c7d463d255ca6a1',
        (('rw [← Real.exp_one_pow]', 'rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m from by\n'
                                    '    simpa only [mul_one] using Real.exp_nat_mul 1 m]'),),
    ),
    'PaddedDescent.F.MarkPi': (
        'cf2bdd481196dcb61076c3f7b8a95ee26beb80ba9d01214a19349b0b468f3499',
        (('layP, vset, filter_filter]\n  congr 1\n  ext e\n  simp [clAt]',
          'layP, vset, filter_filter]\n  congr 1'),),
    ),
    'PaddedDescent.F.MarkSize': (
        '93644c724b6f907137ffeef2dad177e3053cc06c680c1b99d385cec44f03c619',
        (
            ('max_eq_right hp.le]\n      congr 1\n      ext e\n      simp',
             'max_eq_right hp.le]\n      congr 1'),
            ('length_filter_eq_card]\n  congr 1\n  ext e\n  simp [clAt]',
             'length_filter_eq_card]\n  congr 1'),
            ('rw [← card_filter, tst, length_filter_eq_card]\n    congr 1\n    ext e\n    simp',
             'rw [← card_filter, tst, length_filter_eq_card]\n    congr 1'),
        ),
    ),
    'PiecesCounted.Trimmed': (
        '24d36cc0f7e6070a0c01d2b4fe46cf91e41f138c7f8ab248d46ac9a265888e04',
        (('/-- So is what follows the first answer. -/\n'
          'theorem afterFirst_polyT : PolyT afterFirst := by unfold afterFirst; fun_prop',
          'set_option synthInstance.maxSize 512 in\n'
          '/-- So is what follows the first answer. -/\n'
          'theorem afterFirst_polyT : PolyT afterFirst := by\n'
          '  unfold afterFirst\n'
          '  repeat\' first\n'
          '    | apply PolyT.sumElim (s := Prod.snd)\n'
          '    | apply PolyT.sumElim\n'
          '    | apply PolyT.inl\'\n'
          '    | apply PolyT.inr\'\n'
          '    | apply PolyT.ite\'\n'
          '    | apply PolyT.cond\'\n'
          '    | apply PolyT.decide_leZ\n'
          '    | apply PolyT.decide_eq\n'
          '  all_goals fun_prop'),),
    ),
    'ToTuring.Lib.Int': (
        '8b01a60c1fb793f78c4e75c40519257f1b936bfb71a32462755a5a162a82daf3',
        (
            ('PolyT (fun x => (s x && decide (n x ≠ 0), n x)) := by fun_prop',
             'PolyT (fun x => (s x && decide (n x ≠ 0), n x)) :=\n'
             '    prodMk (and\' hs (decide_ne hn (const 0))) hn'),
            ('decide ((sgn p.1, p.1.natAbs) = (sgn p.2, p.2.natAbs))) := by fun_prop',
             'decide ((sgn p.1, p.1.natAbs) = (sgn p.2, p.2.natAbs))) :=\n'
             '    decide_eq (by fun_prop) (by fun_prop)'),
        ),
    ),
    'ToTuring.Lib.List1': (
        'b1a2ba4a7b2015bae71790d7c727420079a680a74e51ef90cb6ae486e18641dd',
        (
            ('| cons e r ih => cases hfe : f x e <;> simp [ih, hfe]\n\n@[fun_prop] theorem all',
             '| cons e r ih =>\n      simp at ih\n'
             '      cases hfe : f x e <;> simp [ih, hfe]\n\n@[fun_prop] theorem all'),
            ('| cons e r ih => cases hfe : f x e <;> simp [ih, hfe]\n\nend Groundwork.PolyT',
             '| cons e r ih =>\n      simp at ih\n'
             '      cases hfe : f x e <;> simp [ih, hfe]\n\nend Groundwork.PolyT'),
        ),
    ),
    'ToTuring.Lib.List1b': (
        'c69d3eeb9bbcb2977db78e05f1a4277d6752d4efd41c395b39a8222950b09991',
        (('(f := fun p c r => (p.1.1 && decide (p.2 = c), r)) '
          '(by fun_prop) (by fun_prop) (by fun_prop)).congr',
          '(f := fun p c r => (p.1.1 && decide (p.2 = c), r)) '
          '(by fun_prop) (by fun_prop) (by\n'
          '      exact prodMk (and\' (by fun_prop) (decide_eq (by fun_prop) (by fun_prop)))\n'
          '        (by fun_prop))).congr'),),
    ),
    'ToTuring.Lib.List3': (
        '2c383dd74dedd0b49809226eae32ff7a18cf9d3adada97f471f974c2f22d87aa',
        (
            ('PolyT (fun x => (l x).any fun e => decide (b x = e)) := by fun_prop',
             'PolyT (fun x => (l x).any fun e => decide (b x = e)) :=\n'
             '    any (decide_eq (by fun_prop) (by fun_prop)) hl'),
            ('| cons e r ih => cases hfe : f x e <;> simp [ih, hfe]\n\n/-- The list without',
             '| cons e r ih =>\n      simp at ih\n'
             '      cases hfe : f x e <;> simp [ih, hfe]\n\n/-- The list without'),
        ),
    ),
    'ToTuring.Lib.Nat1': (
        '9eb8a0ecdd9377150aba7dc7d97d2968c2b9a3e53f0d5536a3f6fb2e191acd7b',
        (('decide (Nat.bits p.1 = Nat.bits p.2)) := by fun_prop',
          'decide (Nat.bits p.1 = Nat.bits p.2)) :=\n'
          '    decide_eq (by fun_prop) (by fun_prop)'),),
    ),
    'ToTuring.Lib.Nat1b': (
        '4b879890829f3bf4f98a33fcb38e9fe41f5ab3f3040d5ad83c54f6a4d7d28dd8',
        (
            ('public import ToTuring.Lib.Nat1',
             'public import ToTuring.Lib.Nat1\nimport Mathlib.Data.Nat.Bitwise'),
            ('(countP (f := fun x e => decide (e = b x)) (by fun_prop) hl).congr',
             '(countP (f := fun x e => decide (e = b x)) '
             '(decide_eq (by fun_prop) (by fun_prop)) hl).congr'),
            ('foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (by fun_prop) (by fun_prop)',
             'foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (by fun_prop)\n'
             '      (ite\' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))'),
        ),
    ),
    'ToTuring.Poly.Decode': (
        '0705e26315ae8d1b3505d2af22e04e9e0758bef6b303dda88b212b8f61a69606',
        (('PolyT.take (by fun_prop) hr',
          'PolyT.take (PolyT.div (PolyT.length hb) (PolyT.mul (PolyT.const 3) hw)) hr'),),
    ),
    'ToTuring.Poly.Sat': (
        'fb1ac595e2590ee465579f874dcbdb94841369c31c8b9bf81f9a677ea07b8ce7',
        (('by unfold posZ; fun_prop',
          'by\n  unfold posZ\n  exact PolyT.decide_ltZ (PolyT.const 0) PolyT.id\''),),
    ),
    'WidthK.Poly.Decode': (
        '28b41ac4f23927d7992d883925389ce610d842b12acf2840771264860581d829',
        (('PolyT.take (by fun_prop) hr',
          'PolyT.take (PolyT.div (PolyT.length hb) (PolyT.mul (PolyT.const k) hw)) hr'),),
    ),
}
IMPORT = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)', re.M)


def require_resources():
    for attempt in range(3):
        try:
            timestamp = WATCHDOG.read_text(encoding='utf-8').splitlines()[0][:19]
            heartbeat = datetime.datetime.strptime(timestamp, '%Y-%m-%d %H:%M:%S')
            break
        except (OSError, ValueError, IndexError):
            if attempt == 2:
                sys.exit(f'Cannot read the project watchdog heartbeat at {WATCHDOG}')
            # The watchdog truncates its heartbeat file before rewriting it.
            time.sleep(0.1)
    age = (datetime.datetime.now() - heartbeat).total_seconds()
    if not 0 <= age < 120:
        sys.exit(f'Project watchdog heartbeat is outside its 120-second window ({age:.0f} seconds)')
    available = shutil.disk_usage(ROOT).free
    if available < FREE_SPACE_FLOOR:
        sys.exit(f'Only {available:,} free bytes; need {FREE_SPACE_FLOOR:,} for counting replay')


def run_checked(command, timeout, env=None, capture=True):
    require_resources()
    if not capture:
        return subprocess.run(command, cwd=ROOT, timeout=timeout, env=env)
    # Redirect to a file so a subprocess timeout cannot wait for an inherited
    # pipe to close. The job terminates all descendants when this runner exits.
    with tempfile.TemporaryFile(dir=PRIVATE) as log:
        result = subprocess.run(command, cwd=ROOT, timeout=timeout, env=env,
                                stdout=log, stderr=subprocess.STDOUT)
        log.seek(0)
        result.stdout = log.read().decode('utf-8', errors='replace').replace('\r\n', '\n')
    return result


def build_environment():
    version_check = run_checked([LEAN, '--version'], 30)
    version_check.check_returncode()
    version = version_check.stdout.strip()
    if 'version 4.36.0,' not in version or f'commit {LEAN_REVISION},' not in version:
        sys.exit(f'Unexpected compiler: {version}')
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    packages = manifest['packages']
    if not any(p['name'] == 'mathlib' and p['rev'] == MATHLIB_REVISION for p in packages):
        sys.exit(f'Expected Mathlib {MATHLIB_REVISION} in lake-manifest.json')
    lib_dirs = []
    git_env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0')
    for package in reversed(packages):
        directory = (ROOT / manifest['packagesDir'] / package['name']).resolve()
        actual = subprocess.check_output([
            'git', '-c', f'safe.directory={directory.as_posix()}', '-C', directory,
            'rev-parse', 'HEAD',
        ], env=git_env, text=True).strip()
        if actual != package['rev']:
            sys.exit(f'Package revision mismatch: {directory} ({actual})')
        lib_dirs.append(directory / '.lake/build/lib/lean')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [OUTPUT, *lib_dirs])))
    identity = [version, LEAN_OPTIONS, [(p['name'], p['rev']) for p in packages]]
    return env, json.dumps(identity).encode()


def source_for_build(name, relative, original):
    family = 'GeneralPieces.GenF.'
    derivative = DERIVATIVE_PORT.get(name.removeprefix(family)) if name.startswith(family) else None
    pattern = (derivative or PRODUCT_PORT.get(name) or PRODUCT_ONE_PORT.get(name)
               or TM_CODE_PORT.get(name))
    exact = EXACT_PORT.get(name)
    if pattern is None and exact is None:
        return UPSTREAM / relative, original
    digest = hashlib.sha256(original).hexdigest()
    if (pattern and digest != pattern[0]) or (exact and digest != exact[0]):
        sys.exit(f'Pinned source checksum mismatch: {relative}')
    patched = original
    if derivative:
        patched, changed = re.subn(rb'\bpderiv (A|R|S|Tv) ', rb'pderiv (R := \1) ', original)
    elif name in PRODUCT_ONE_PORT:
        patched, changed = re.subn(rb'\bprod_le_one (?=\()', 'prod_le_one₀ '.encode(), original)
    elif name in PRODUCT_PORT:
        patched, changed = re.subn(rb'\bprod_le_prod (?=\()', 'prod_le_prod₀ '.encode(), original)
    elif name in TM_CODE_PORT:
        patched, changed = re.subn(rb'(?<![.\w])code\b', b'TM.code', original)
    if pattern and changed != pattern[1]:
        sys.exit(f'Unexpected compatibility match count: {relative}')
    if exact:
        for old, new, *count in exact[1]:
            expected_count = count[0] if count else 1
            if patched.count(old.encode()) != expected_count:
                sys.exit(f'Unexpected exact compatibility match: {relative}: {old}')
            patched = patched.replace(old.encode(), new.encode())
    target = PORT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.is_file() or target.read_bytes() != patched:
        target.write_bytes(patched)
    return target, patched


def pinned_sources():
    archive_path = PRIVATE / 'source.tar.gz'
    if not archive_path.is_file() or hashlib.sha256(archive_path.read_bytes()).hexdigest() != ARCHIVE_HASH:
        sys.exit(f'Expected pinned source archive at {archive_path} with SHA-256 {ARCHIVE_HASH}')
    prefix = Path(f'formal-math-{SOURCE_REVISION}/eth')
    sources = {}
    imports = {}
    legal_files = {Path('LICENSE'), Path('NOTICE')}
    with tarfile.open(archive_path, 'r:gz') as archive:
        for member in archive:
            path = Path(member.name)
            if not member.isfile() or not path.is_relative_to(prefix):
                continue
            relative = path.relative_to(prefix)
            is_source = relative.parts[0] == 'proof' and relative.suffix == '.lean'
            if not is_source and relative not in legal_files:
                continue
            actual = UPSTREAM / relative
            with archive.extractfile(member) as content:
                original = content.read()
            if not actual.is_file() or actual.read_bytes() != original:
                sys.exit(f'Extract {relative} verbatim from the pinned archive')
            if not is_source:
                continue
            parts = relative.with_suffix('').parts
            name = '.'.join(parts[2:]) if len(parts) > 2 else parts[-1]
            if name in sources:
                sys.exit(f'Module name occurs twice: {name}')
            path, data = source_for_build(name, relative, original)
            sources[name] = path, data
            txt = data.decode('utf-8-sig')
            imports[name] = set(IMPORT.findall(txt))
    return sources, imports


def build_order(ends, imports):
    graph = TopologicalSorter()
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        children = sorted(imports[name] & imports.keys())
        graph.add(name, *children)
        for child in children:
            visit(child)

    for name in ends:
        visit(name)
    order = tuple(graph.static_order())
    external = set().union(*(imports[x] for x in order)) - seen
    print(f'{len(order)} modules: {len(external)} external imports', flush=True)
    if ends == tuple(ENTRY_POINTS) and (len(order), len(external)) != (633, 143):
        sys.exit('Unexpected import closure for the five entry points')
    return order


def compile_module(path, target, env, timeout):
    target.parent.mkdir(parents=True, exist_ok=True)
    proof = (PORT if path.is_relative_to(PORT) else UPSTREAM) / 'proof'
    library = proof if path.parent == proof else proof / path.relative_to(proof).parts[0]
    cmd = [LEAN, *LEAN_OPTIONS, '-R', library, '-o', target, path]
    return run_checked(cmd, timeout, env)


def audit(env, deadline):
    timeout = min(300, deadline - time.monotonic())
    if timeout <= 0:
        sys.exit('Replay finished at the time limit; resume with --audit')
    run = run_checked([LEAN, *LEAN_OPTIONS, PRIVATE / 'Audit.lean'], timeout, env)
    print(run.stdout, end='', flush=True)
    results = {}
    for name, listing in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", run.stdout, re.M):
        results[name] = {axiom.strip() for axiom in listing.split(',') if axiom.strip()}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms$", run.stdout, re.M):
        results[name] = set()
    if (run.returncode or results.keys() != set(ENTRY_POINTS.values())
            or any(axioms - STANDARD_AXIOMS for axioms in results.values())):
        sys.exit('The five-entry-point axiom audit failed')
    print(f'{len(results)} entry points passed the axiom audit', flush=True)


def replay(order, sources, imports, env, identity, deadline, audit_only):
    keys = {}
    reused = 0
    for index, name in enumerate(order, 1):
        path, data = sources[name]
        target = OUTPUT.joinpath(*name.split('.')).with_suffix('.olean')
        stamp = target.with_suffix('.build-key')
        deps = sorted(imports[name] & sources.keys())
        inputs = [identity, name.encode(), data, *(keys[dep] for dep in deps)]
        key = hashlib.sha256(b'\0'.join(inputs)).hexdigest().encode()
        keys[name] = key
        if target.is_file() and stamp.is_file() and stamp.read_bytes() == key:
            reused += 1
            continue
        if audit_only:
            sys.exit(f'Run the replay before auditing (missing or stale {name})')
        available = shutil.disk_usage(ROOT).free
        remaining = deadline - time.monotonic()
        if available < FREE_SPACE_FLOOR or remaining <= 0:
            sys.exit(f'Stopped at {index - 1}/{len(order)} modules with {available:,} free bytes '
                     f'and {max(remaining, 0):.0f} seconds remaining')
        stamp.unlink(missing_ok=True)
        timeout = min(MODULE_TIMEOUT, remaining)
        try:
            result = compile_module(path, target, env, timeout)
        except subprocess.TimeoutExpired:
            sys.exit(f'Compilation of {name} exceeded its {timeout:.0f}-second limit')
        output = result.stdout
        if result.returncode:
            print(f'FAILED: {name}\n{output}', flush=True)
            sys.exit(f'{index - 1}/{len(order)} built; 1 failed')
        if output:
            print(output, end='', flush=True)
        stamp.write_bytes(key)
        if index % 25 == 0:
            print(f'{index}/{len(order)} built', flush=True)
    print(f'{len(order)}/{len(order)} built ({reused} cached); 0 failed', flush=True)


def main():
    if sys.argv[1:2] == ['--env']:
        if len(sys.argv) <= 2:
            sys.exit('Pass the command to run after --env')
        contain_process_tree()
        env, _ = build_environment()
        env['LEAN_PATH'] += os.pathsep + str(ROOT / '.lake/build/lib/lean')
        return run_checked(sys.argv[2:], MODULE_TIMEOUT, env, capture=False).returncode
    parser = argparse.ArgumentParser(description='Replay the pinned counting proofs in a private Lean library')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--only', nargs='+', metavar='MODULE')
    mode.add_argument('--check-source', action='store_true')
    mode.add_argument('--audit', action='store_true')
    parser.add_argument('--time-limit', type=int, default=14400, metavar='SECONDS')
    args = parser.parse_args()
    if args.time_limit < 1:
        parser.error('--time-limit must be positive')
    sources, imports = pinned_sources()
    ends = tuple(args.only or ENTRY_POINTS)
    if missing := set(ends) - sources.keys():
        parser.error(f'Unknown modules: {", ".join(sorted(missing))}')
    order = build_order(ends, imports)
    if args.check_source:
        print(f'{len(sources)} pinned Lean sources, license and notice verified', flush=True)
        return 0
    contain_process_tree()
    deadline = time.monotonic() + args.time_limit
    env, identity = build_environment()
    replay(order, sources, imports, env, identity, deadline, args.audit)
    if not args.only:
        audit(env, deadline)
    return 0


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')
    try:
        sys.exit(main())
    except subprocess.TimeoutExpired as error:
        sys.exit(f'Command exceeded its {error.timeout:.0f}-second limit: {error.cmd[0]}')
