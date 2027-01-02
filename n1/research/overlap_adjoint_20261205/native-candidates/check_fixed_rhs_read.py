"""Exact finite diagnostic of fixed-record local repair and read closure."""
from itertools import product
from pathlib import Path
P=Path(__file__).parent
S=(P/'ActualOriginalFixedRHSReadJan02.lean').read_text()
assert 'generatedReferenceLocalAt CF' in S
assert 'actualExtendedRepairTolerance432 R' in S and 'actualExtendedRepairNet432 RF.net) 5' in S
assert 'fixedRoleRaw_subset_original' in S and 'actualOldRHSCompleteFineRawRead432 RF F' in S
assert 'actualOldColumnRawReads432 F e' in S
for name in ['ActualOriginalCorrectedDirectProvenanceJan02','ActualOriginalCorrectedUsedNumericJan02']:
 s=(P/(name+'.lean')).read_text()
 assert 'variable (agree:' not in s
 assert 'variable (hRaw:' not in s and 'variable (hRepair:' not in s
 assert 'fixedRoleAgree (m:=M.val) RF C.forest' in s
 assert 'fixedRoleIncomingEq (m:=M.val) RF C.forest' in s
# Synthetic nested owner closure fixture only. Rank5 finite deterministic local
# pass/net tests include negative candidates. Same local queries, independent
# exterior changes. No approximation or actual physical positivity claim.
owners=[0,1,1,2,2,3]
closures=[{0},{0,1,2},{0,1,2,3,4},{5}]
assert all(closures[owners[e]]<=C for C in closures for e in C)
rank=[0,1,2,4]
nets=[[0,1,2],[2,1,0],[2,0,1],[1,0,2]]
def repair(U):
 frame=[0]*4
 def ref(e):
  c=owners[e]
  # failed pass triggers same ordered candidate frame; exact integer model
  return U[e] if sum(U[i] for i in closures[c])%3==0 else frame[c]
 for k in range(5):
  W=[ref(e) for e in range(6)]
  new=frame[:]
  for c,C in enumerate(closures):
   if rank[c]==k:
    new[c]=next((x for x in nets[c] if all((W[e]+x)%3!=2 for e in C if owners[e]!=c)),0)
  frame=new
 return [ref(e) for e in range(6)]
cases=0
for U in product(range(2),repeat=6):
 for V in product(range(2),repeat=6):
  a,b=repair(U),repair(V)
  for e in range(6):
   if all(U[l]==V[l] for l in closures[owners[e]]):
    assert a[e]==b[e]
    cases+=1
# guard and clip read rosters union their actual raw owner closures.
for mask in range(64):
 chosen={i for i in range(6) if mask>>i&1}
 col={i for i in chosen if i%2==0}
 incoming=chosen-col
 raw={i for i in chosen if i%3==0}
 paths=[{i,(i+1)%6} for i in range(6)]
 full=raw|set.union(set(),*(paths[e] for e in col))|set.union(set(),*(closures[owners[e]] for e in incoming))
 assert all(paths[e]<=full for e in col)
 assert all(closures[owners[e]]<=full for e in incoming)
 cases+=1
print('PASS: exact fixed-role source structure, nested local closure, and raw unions:',cases)
