"""R141 independent native-source pin audit and exact good-sheet/killed/Neumann checks.
Finite controls of the mechanism, not a simulation of the SU(2) model.
Run next to pinned source notes, or from the cloud research workspace.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import combinations, product

D = Path(__file__).resolve().parent
pins = {
    "local_center_decoder_six_addendum.md":"53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff",
    "local_center_decoder_candidate.md":"fee7d7d66e272429b4f7a2557150679673f9e5ca",
    "local_center_decoder_six_review.md":"e102bada4dee5e016d8f5d53238461de33282925",
    "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "hodge139.md":"7951a9720f66e1c92a2437038609ba90fe35262b",
    "hodge140.md":"14ef665f9fa9043de0063f0fdf6adea6184abf99",
    "quotient_clock140.md":"bf0508cd7d4ee77ab4ee84146f989119e38eb318",
}
for key,sha in pins.items():
    p = D/key
    if not p.exists():
        p = D.parent/"r140_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203"/key
    b = p.read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest() == sha

# Fiber character of one center cochain, raw unnormalized true weights.
# A={y0,y1}; two good lifts out of four at each; lifts with opposite
# plaquette class can have nonzero actual weight even above A.
ys = [0,1,2]
states = list(product(ys,range(4)))
def good(y,z): return y<2 and (z&1)==y
def weight(y,z):
    if good(y,z): return [40,60][y]
    return [1,3,2][y]
w = [F(weight(*s)) for s in states]
mass=sum(w); mu=[x/mass for x in w]
p_good = sum(p for s,p in zip(states,mu) if good(*s))
gamma=[F(2,5),F(3,5)]
nu=[sum(p for (q,z),p in zip(states,mu) if q==j) for j in ys]
assert [q/sum(nu[:2]) for q in nu[:2]] != gamma
for y in ys[:2]:
    assert sum(good(y,z) for z in range(4))==2
    assert sum(mu[i] for i,s in enumerate(states) if s[0]==y and good(*s)) / p_good == gamma[y]

# Micro P from symmetric conductances with each good sheet the same
# interior exchange and true two exit transitions. Bad sources may
# return, so true projection is not the killed Markov process.
size=len(states); C=[[F(0) for _ in states] for _ in states]
def edge(s1,s2,cond):
    i,j=states.index(s1),states.index(s2)
    C[i][j]+=cond; C[j][i]+=cond
for z in (0,2):
    edge((0,z),(1,z^1),6)
    edge((0,z),(2,z),F(1,3))
    edge((1,z^1),(2,z^1),F(1,2))
for y in ys:
    for z in range(4):
        if not good(y,z):
            s=(y,z); v=(2,(z+1)%4)
            if s!=v: edge(s,v,F(1,50))
P=[[C[i][j]/w[i] for j in range(size)] for i in range(size)]
for i in range(size): P[i][i] = 1-sum(P[i])
assert all(x>=0 for row in P for x in row)
assert all(mu[i]*P[i][j]==mu[j]*P[j][i] for i,j in product(range(size),repeat=2))
K=[[F(0) for _ in range(2)] for _ in range(2)]
for y,z in ((0,0),(1,1)):
    i=states.index((y,z))
    for y1 in (0,1):
        K[y][y1]=sum(P[i][j] for j,a in enumerate(states) if a[0]==y1 and good(*a))
N=[row[:] for row in K]
for i in range(2): N[i][i]+=1-sum(N[i])
assert all(gamma[i]*N[i][j]==gamma[j]*N[j][i] for i,j in product(range(2),repeat=2))
def ident(n):return [[F(int(i==j)) for j in range(n)] for i in range(n)]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)]for row in A]
def pair(m,x,T,y):return sum(m[i]*x[i]*sum(v*z for v,z in zip(row,y)) for i,row in enumerate(T))
kn,nn,pn=ident(2),ident(2),ident(size)
v=[1,1]; checks=0
for t in range(9):
    loss=1-pair(gamma,v,kn,v)
    hit=1-p_good*(1-loss)
    # Expected number of entries from a good into a bad state + initial bad probability.
    initial_flux=p_good*(1-pair(gamma,v,K,v))
    assert hit<=1-p_good+t*initial_flux
    assert all(nn[i][j]>=kn[i][j] for i,j in product(range(2),repeat=2))
    for x in product((-1,1),repeat=3):
        for y in product((-1,1),repeat=3):
            d=pair(gamma,x[:2],nn,y[:2])-pair(gamma,x[:2],kn,y[:2])
            assert abs(d)<=loss
            mx=[x[s[0]] for s in states]; my=[y[s[0]] for s in states]
            assert abs(pair(mu,mx,pn,my)-pair(gamma,x[:2],nn,y[:2]))<=2*hit
            checks+=1
    kn,nn,pn=mm(kn,K),mm(nn,N),mm(pn,P)
assert 6+4+2-24 == 2+4+4+2-24 == -12
assert 2+4-12 == -6  # sqrt(V^2 * e^(-6 beta)), physical a^-2 times V e^-3beta
# Pointwise positivity of kernel difference is not positivity as an operator.
K0=[[F(1,2),F(1,2)],[F(1,2),F(0)]]
N0=[[F(1,2),F(1,2)],[F(1,2),F(1,2)]]
K0=[[(K0[i][j]+int(i==j))/2 for j in range(2)] for i in range(2)]
N0=[[(N0[i][j]+int(i==j))/2 for j in range(2)] for i in range(2)]
assert K0[0][0]*K0[1][1]-K0[0][1]**2>=0 and N0[0][0]*N0[1][1]-N0[0][1]**2>=0
Ku,Nu=mm(K0,K0),mm(N0,N0)
delta=[[Nu[i][j]-Ku[i][j] for j in range(2)] for i in range(2)]
assert all(z>=0 for row in delta for z in row) and delta[0][0]*delta[1][1]-delta[0][1]**2<0

# Actual cubical torus cochains over F2: d2 tau tests plus six surface
# parities have kernel precisely im(d1). Includes explicit nontrivial cocycles.
def rank_f2(rows):
    piv={}
    for row in rows:
        while row:
            k=row.bit_length()-1
            if k not in piv:
                piv[k]=row; break
            row ^= piv[k]
    return len(piv)
def check_flux(n):
    points=list(product(range(n),repeat=4)); axes=tuple(range(4))
    cells={k:[(x,I) for x in points for I in combinations(axes,k)] for k in (1,2,3)}
    idx={k:{c:i for i,c in enumerate(v)} for k,v in cells.items()}
    def plus(x,i): return tuple((v+int(j==i))%n for j,v in enumerate(x))
    def boundary(k):
        out=[]
        for x,I in cells[k+1]:
            b=0
            for i in I:
                J=tuple(j for j in I if j!=i)
                b ^= (1<<idx[k][x,J]) ^ (1<<idx[k][plus(x,i),J])
            out.append(b)
        return out
    d1,d2=boundary(1),boundary(2)
    H=list(combinations(axes,2)); flux=[]
    for I in H:
        flux.append(sum(1<<idx[2][x,I] for x in points if all(x[j]==0 for j in axes if j not in I)))
    for row in d2+flux:
        acc=0
        while row:
            b=row&-row; row ^= b; acc ^= d1[b.bit_length()-1]
        assert acc==0
    assert len(d1)-rank_f2(d1)-rank_f2(d2)==6
    assert len(d1)-rank_f2(d2+flux)==rank_f2(d1)
    for i,I in enumerate(H):
        c=sum(1<<idx[2][x,I] for x in points if all(x[j]==0 for j in I))
        assert all(not((c&b).bit_count()%2) for b in d2)
        assert [(c&b).bit_count()%2 for b in flux]==[int(i==j) for j in range(6)]
    return (n,rank_f2(d1),rank_f2(d2))
ranks=[check_flux(n) for n in (2,3)]
# Target fundamental trace zero: both curvature frames give its displayed
# value zero, while six-face admissibility determines the relative cochain.
cp=[F(0)]+[F(4,5)]*5
assert [sum(1-z*c for c in cp) for z in (1,-1)] == [2,10]
assert 2 < 6-F(3,8) < 10

print(f"PASS: {len(pins)} pinned native sources, exact conditional-vs-marginal distinction, {checks} signed killed/reflected path comparisons, exit union bound at nine clocks, positivity-vs-Loewner negative control, K=1 physical exponent -12; 4-torus cochain ranks {ranks} and zero-trace guard.")
