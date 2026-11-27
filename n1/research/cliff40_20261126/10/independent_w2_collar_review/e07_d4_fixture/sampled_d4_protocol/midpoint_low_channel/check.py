import argparse,hashlib,json
from fractions import Fraction as F
from pathlib import Path
a=argparse.ArgumentParser()
for k in ('time-receipt','eb-receipt'):
    a.add_argument('--'+k,type=Path,required=True)
a=a.parse_args()
pins={
'time_receipt':'a58cda21a77291c045463e319d055757c3bf6a2ec376d4993cd8bd7924019a67',
'eb_receipt':'61410301ac50b975278a5bd722e1fb500505fda42ed45e7576797e3856599ce0'}
def read(k):
    b=getattr(a,k).read_bytes()
    if hashlib.sha256(b).hexdigest()!=pins[k]:raise ValueError(k+' checksum')
    return json.loads(b,parse_float=F)
dr,br=read('time_receipt'),read('eb_receipt')
J=[x[1] for x in dr['J']]
D=[x[1] for x in dr['D4']]
B=br['BB_source_B']
Br= [x[1][1] for x in br['reflected_point_projected']]
# Exact algebra on binary values encoded as decimals; compare to rounded stored D4 within receipt tolerance.
rev=lambda x:[[r[0],-r[1]] for r in reversed(x)]
def divergence(Q):
    return [[((-1 if t==0 else 1)*Q[(t-1)%6][p]-Q[t][p])/2 for p in range(2)] for t in range(6)]
calc=divergence(J); rev_calc=divergence(rev(J))
ix=(0,5,4,3,2,1); ap=(1,-1,-1,-1,-1,-1)
R_site=lambda x:[[ap[t]*(-1)**p*x[ix[t]][p] for p in range(2)] for t in range(6)]
assert rev_calc==R_site(calc) and Br==R_site(B)
maxerr=max(abs(x-y) for ar,br in zip(calc,D) for x,y in zip(ar,br))
assert maxerr<F(1,10**15)
support=lambda t: sorted({(t+d)%6 for d in range(-2,3)})
candidates=[t for t in range(6) if 0 not in support(t)]
assert candidates==[3]
pair=lambda a,b:[(x+y)/2 for x,y in zip(a,b)]
dmid=pair(calc[3],rev_calc[3]); bmid=pair(B[3],Br[3])
assert dmid[0]==bmid[0]==0 and dmid[1]!=0 and bmid[1]!=0
# Report quotients only as point diagnostics, never a choice of a physical c.
div=lambda a,b:[None if y==0 else float(x/y) for x,y in zip(a,b)]
bond_center=[pair(J[t],rev(J)[t]) for t in (2,3)]
assert bond_center[0][0]==bond_center[1][0] and bond_center[0][1]==-bond_center[1][1]
out=dict(status='PASS',scope='no solves; exact arithmetic on archived decimal readouts, not interval enclosure or physical normalization',
    support={t:support(t) for t in range(6)},disjoint_times=candidates,archive_divergence_rounding_delta=float(maxerr),
    midpoint=dict(raw_D4_source_B=list(map(float,calc[3])),raw_BB=list(map(float,B[3])),
        paired_D4_source_B=list(map(float,dmid)),paired_BB=list(map(float,bmid)),paired_raw_ratio=div(dmid,bmid)),
    point_raw_D4_to_BB_ratio={t:div(calc[t],B[t]) for t in (2,3,4)},
    raw_J_to_BB_same_index_counterread={t:div(J[t],B[t]) for t in (2,3,4)},
    paired_adjacent_bonds=list(map(lambda q:list(map(float,q)),bond_center)),source_receipt_sha256=pins)
print(json.dumps(out,indent=2))

