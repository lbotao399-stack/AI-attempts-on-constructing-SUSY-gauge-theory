"""Source-only fresh actual first-exponent root registration.
Read master, write separate output. Prior q support is actual immutable
previous emitter X, not a numerical field-dependent callback.
"""
from pathlib import Path
import argparse
p=argparse.ArgumentParser()
p.add_argument('original',type=Path);p.add_argument('output',type=Path)
a=p.parse_args();assert a.original.resolve()!=a.output.resolve()
s=a.original.read_text()
old='variable (globalOriginalESupport:(k:Key)→IndependentSource k→Finset (Site N.val))'
new='''-- Previous complete emitted q support on the SAME current fine
-- native sites, supplied by the actual previous connected/restore
-- emitter. Do not include previous final flag-only halos here.
-- Those enter priorShape.reads as the next raw queries.
variable (priorQSupport:Q→Finset (Site N.val))
def actualExplicitMasterGroupedESupportJan02(e:E):Finset (Site N.val):=by
  classical
  exact ((priorShape.keys.filter (fun q=>decide (priorShape.emission q=.inl e))).toFinset).biUnion priorQSupport
-- Every actual selected positive E exponent has genuine rooted
-- emitted support. This is the required source receipt for the
-- actual previous physical emitter, not a numerical survival test.
variable (priorEAnchor:E→Site N.val)
variable (priorEAnchorMem:∀e:E,0<mult (.inl e)→
  priorEAnchor e∈actualExplicitMasterGroupedESupportJan02 priorQSupport e)
def actualExplicitMasterOriginalESupportJan02(k:Key)(_q:IndependentSource k):Finset (Site N.val):=
  match k.val with
  | .inr (.inr (.inr ⟨.inl e,_⟩))=>actualExplicitMasterGroupedESupportJan02 priorQSupport e
  | _=>∅
local notation "globalOriginalESupport"=>actualExplicitMasterOriginalESupportJan02 priorQSupport

-- Explicit STRUCTURAL root at every numbered exponent copy,
-- regardless of first basis, first mark, path coefficient or guard.
-- The native post key carries the actual first author-reindexed slot.
def actualExplicitMasterExponentRootJan02(k:Key):List Read:=
  match k.val with
  | .inr (.inr (.inr ⟨.inl e,_⟩))=>[.fineSite (priorEAnchor e)]
  | .inr (.inr (.inr ⟨.inr (.inl d),_⟩))=>[.coarseSite d.1.1]
  | .inr (.inr (.inr ⟨.inr (.inr s),_⟩))=>[.coarseSite s.1.1]
  | _=>[]
local notation "MasterExponentRootRead"=>actualExplicitMasterExponentRootJan02 priorEAnchor
'''
assert s.count(old)==1
s=s.replace(old,new)
# The exact same root list must appear in complete branch base,
# replay trace complete read and actual native validity reentry.
# This includes the pre-role base; no numerical read or factor added.
needle='globalReads k++actualExplicitMasterCQueryReadsJan02 k++'
assert s.count(needle)>=3
s=s.replace(needle,'globalReads k++MasterExponentRootRead k++actualExplicitMasterCQueryReadsJan02 k++')
a.output.write_text(s)
print('Patched',s.count('MasterExponentRootRead k'),'actual pregraph/replay source paths')
