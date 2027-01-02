"""Isolated source-only patch; read input compiler, write NEW output, never edit input.
Original master fixed I -> computed I carrier. Keeps requested I in assembly
receipt, not in shared master population. Native replay pending.
"""
import argparse
from pathlib import Path
import re
parser=argparse.ArgumentParser()
parser.add_argument('original',type=Path)
parser.add_argument('output',type=Path)
a=parser.parse_args()
assert a.original.resolve()!=a.output.resolve()
s=a.original.read_text()
assert 'def actualExplicitMasterGlobalMarksJan02' not in s
old='variable (IGlobal:Finset Mark)\nlocal notation "Choice" p=>actualExplicitGlobalRareSelectionsJan02 p.1 IGlobal'
new='''-- One complete marked bank before choosing the physical local chart.
-- A valid original chain determines its global external labels uniquely.
-- IGlobal below is retained ONLY as requested assembly coefficient.
def actualExplicitMasterGlobalMarksJan02(p:BaseGB):Finset Mark:=
  ActualExplicitProvenanceChainFiberJan02.basisUnion ((List.ofFn p.2.2).map Prod.fst)
local notation "baseMarks" p=>actualExplicitMasterGlobalMarksJan02 p
variable (IGlobal:Finset Mark)
local notation "Choice" p=>actualExplicitGlobalRareSelectionsJan02 p.1 (baseMarks p)'''
assert s.count(old)==1
s=s.replace(old,new)
old='local notation "GB"=>Σp:BaseGB,Choice p'
assert s.count(old)==1
s=s.replace(old,old+'\nlocal notation "Marks" p=>baseMarks p.1')
s=s.replace('-- When IGlobal is empty this leaves the SINGLE empty chain at','-- When computed external marks are empty this leaves the SINGLE empty chain at')
s=s.replace('valid IGlobal (List.ofFn p.1.2.2)','valid (Marks p) (List.ofFn p.1.2.2)')
s=s.replace('actualExplicitGlobalMasterBranchesJan02 IGlobal','actualExplicitGlobalMasterBranchesJan02')
# literal p or p' branches, same original first lists
s=re.sub(r"(p(?:')?)[.]1[.]1 IGlobal",r"\1.1.1 (Marks \1)",s)
s=re.sub(r"IGlobal \(gcs (p(?:')?)\)",r"(Marks \1) (gcs \1)",s)
# owner trace destructured p (only this original context has l+cs)
s=s.replace('l IGlobal cs j a b d bs','l (Marks p) cs j a b d bs')
# assembled Choice has own computed I, not requested external coefficient.
s=s.replace('baseA.1 IGlobal (bC baseA)','baseA.1 (baseMarks baseA) (bC baseA)')
# add exact identity at first complete assembled original mark list proof;
# Y.markValid is actual requested-I reconstruction premise.
needle='theorem actualExplicitMasterAssembleBasisListJan02'
assert s.count(needle)==1
s=s.replace(needle,'''/-- The constructed complete branch's external coefficient is
exactly the requested set, by the original first/remainder chain.
The global source roster itself does not depend on that request. -/
theorem actualExplicitMasterAssembleMarksExactJan02:Marks pA=IGlobal:=by
  unfold actualExplicitMasterGlobalMarksJan02
  rw [show List.ofFn pA.1.2.2=ACs from actualExplicitMasterAssembleMarkListJan02 t X Y Z]
  exact ActualExplicitProvenanceChainFiberJan02.validFirstProjection Y.markValid

'''+needle)
# Reenter actual requested-I reconstruction using computed mark equality.
# Keep original mark-valid proof, rather than assuming all witnesses share I.
s=s.replace('rw [actualExplicitMasterAssembleMarkListJan02 t X Y Z]\n  exact Y.markValid',
  'rw [actualExplicitMasterAssembleMarksExactJan02 t X Y Z,actualExplicitMasterAssembleMarkListJan02 t X Y Z]\n  exact Y.markValid')
s=s.replace('rw [actualExplicitMasterAssembleMarkListJan02 t X Y Z]\n    exact Y.markValid',
  'rw [actualExplicitMasterAssembleMarksExactJan02 t X Y Z,actualExplicitMasterAssembleMarkListJan02 t X Y Z]\n    exact Y.markValid')
# Check no stale direct callback I. Any remaining IGlobal must be
# exact requested assembly external label and the one global declaration.
for i,line in enumerate(s.splitlines(),1):
    if 'IGlobal' in line and not line.lstrip().startswith('--'):
      allowed=('variable (IGlobal:' in line or '=IGlobal' in line or
        'valid IGlobal ACs' in line or '(hI:IGlobal=' in line)
      if not allowed:
        raise ValueError(f'Unreviewed IGlobal at {i}: {line}')
a.output.write_text(s)
print('Patch produced',a.output, 'lines',len(s.splitlines()))
