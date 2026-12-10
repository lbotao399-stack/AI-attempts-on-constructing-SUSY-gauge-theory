"""D06 R128: exact finite diagnostics, not Wilson asymptotic estimates."""
from itertools import product, combinations, permutations
from functools import reduce
from operator import mul
from fractions import Fraction as Q
from collections import defaultdict, Counter
from hashlib import sha1
from pathlib import Path
P=Path(__file__).resolve().parent
pins={
 'r127_research/soft127.md':'8befc7180a636b7208879086355386cc75bf18de',
 'r127_research/soft_review127.md':'93d0a0e46fec34f2e77c236c30bc1df4382a2c33',
 'r127_research/soft_overlap_crossreview127.md':'a6479e6130330aaf3042ef60c235efa9e580819b',
 'r107_research/coarse_clusters_candidate.md':'f9f8b063a1907f69d3bbea3a09e2e775f8b64194',
 'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43'}
for n,h in pins.items():
    f=P/Path(n).name
    if not f.exists():f=P.parent/n
    x=f.read_bytes()
    assert sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()==h
def prod(xs):return reduce(mul,xs,1)
counts=Counter()
# Finite signed (not necessarily ferromagnetic) reflection-orientation factor fixture;
# incl. genuine hard gates, nonconstant scalar insertions and odd cubic terms.
ns=7
factors=[(0,1),(1,2,3),(2,3),(3,4,5),(5,6)]
sgs=list(product((-1,1),repeat=ns))
def fac(s,i):
    vs=[s[k] for k in factors[i]]
    if i==2:return int(vs[0]!=vs[1])
    return 2+(i+1)*int(vs[0]==vs[-1])+int(vs[0]!=vs[1])
mins=[min(fac(s,i) for s in sgs) for i in range(len(factors))]
A=(0,1,2); B=(4,5,6)
def f(s):return s[0]-2*s[2]+3*s[0]*s[1]*s[2]
def g(s):return 2*s[6]+s[4]*s[5]*s[6]
Z=Z2=fg=keep=crosscost=0
for s in sgs:
    tot=prod(fac(s,i) for i in range(len(factors))); Z+=tot; fg+=tot*f(s)*g(s)
    split=0
    for active in product((0,1), repeat=len(factors)):
        w=prod((fac(s,i)-mins[i] if a else mins[i]) for i,a in enumerate(active))
        assert w>=0; split+=w
        if not w:continue
        D=set(A)
        while True:
            old=len(D)
            for i,a in enumerate(active):
                if a and D.intersection(factors[i]):D.update(factors[i])
            if len(D)==old:break
        flips=tuple(-v if j in D else v for j,v in enumerate(s))
        assert f(flips)==-f(s)
        assert prod((fac(flips,i)-mins[i] if a else mins[i]) for i,a in enumerate(active))==w
        if not D.intersection(B):
            assert g(flips)==g(s); counts['no_path_reindexed']+=1
        else:
            keep+=w*f(s)*g(s);crosscost+=w*abs(f(s)*g(s))
        Z2+=w;counts['positive_splits']+=1
    assert split==tot
assert Z==Z2 and fg==keep and abs(fg)<=crosscost and counts['no_path_reindexed']>0
# Conditional projection in sign character basis: mask retained iff all indices visible.
for mask in range(1<<ns):
    D={j for j in range(ns) if mask>>j&1}
    groups=defaultdict(list)
    for s in sgs: groups[tuple(s[i] for i in sorted(D))].append(f(s))
    norm=sum(Q(sum(v)**2,len(v)*len(sgs)) for v in groups.values())
    assert norm==int(0 in D)+4*int(2 in D)+9*int(set(A)<=D)
    counts['walsh_projection']+=1
# Actual SU(2) rational quaternions on paired plaquettes.
I=(Q(1),Q(0),Q(0),Q(0))
def mm(a,b):
    w,x,y,z=a;v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def scalar(t,q):return tuple(t*a for a in q)
def iq(axis,den):
    return tuple([Q(den*den-1,den*den+1)]+[Q(2*den,den*den+1)*int(k==axis) for k in range(3)])
def loop(a):return reduce(mm,a,I)
def gate(a,b):
    for sigma in product((0,1),repeat=4):
        if loop([b[i] if sigma[i] else a[i] for i in range(4)])[0]<=0:return False
    return True
for ex in range(36):
    va=[iq((i+ex)%3,2+(i+ex)%5) for i in range(4)]
    vb=[iq((2*i+ex+1)%3,2+(2*i+ex)%5) for i in range(4)]
    a=[mm(inv(va[i]),va[(i+1)%4]) for i in range(4)]
    b=[mm(inv(vb[i]),vb[(i+1)%4]) for i in range(4)]
    # central-flat and slightly curved noncommutative cases, both true plaquettes admissible
    if ex%2:a[-1]=mm(a[-1],iq(0,10));b[-1]=mm(b[-1],iq(1,10))
    assert loop(a)[0]>0 and loop(b)[0]>0
    good=0;seen=Counter()
    for tau in product((-1,1),repeat=4):
        z=tuple(tau[i]*tau[(i+1)%4] for i in range(4))
        assert prod(z)==1;seen[z]+=1
        c=[scalar(z[i],b[i]) for i in range(4)]
        assert loop(c)==loop(b)
        for i in range(4):
            assert loop(a[:i]+[c[i]]+a[i+1:])==scalar(z[i],loop(a[:i]+[b[i]]+a[i+1:]))
        good+=gate(a,c);counts['quaternion_gauge']+=1
    assert len(seen)==8 and set(seen.values())=={2} and good<=2
    # local tree chart on 3 consecutive edges: identity on tree; root loops last
    aa=[I,I,I,loop(a)];bb=[I,I,I,loop(b)]
    assert gate(aa,bb);counts['repaired_gate']+=1
# Temporal-plaquette variables: exact product-Haar bijection in noncommuting Q8,
# plus actual SU(2) rational matrices showing all time-space gate/action pair
# traces are unchanged under *arbitrary* partial exchanges of increment coordinates.
Q8=[]
for j in range(4):
    for eps in (-1,1): Q8.append(tuple(eps*int(i==j) for i in range(4)))
out=set()
for v in product(Q8,repeat=4):
    inc=tuple(mm(v[i+1],inv(v[i])) for i in range(3))
    u=[v[0]]
    for x in inc:u.append(mm(x,u[-1]))
    assert tuple(u)==v
    out.add((v[0],)+inc);counts['haar_bijection']+=1
assert len(out)==len(Q8)**4
for shift in range(8):
    a=[iq((k+shift)%3,2+k) for k in range(6)]
    b=[iq((2*k+shift+1)%3,3+k) for k in range(6)]
    inc=lambda v:[mm(v[i+1],inv(v[i])) for i in range(len(v)-1)]
    ia,ib=inc(a),inc(b)
    for mask in product((0,1),repeat=len(ia)+1):
        x=[b[0] if mask[0] else a[0]];y=[a[0] if mask[0] else b[0]]
        for j,sw in enumerate(mask[1:]):
            v,w=(ib[j],ia[j]) if sw else (ia[j],ib[j])
            x.append(mm(v,x[-1]));y.append(mm(w,y[-1]))
        ix,iy=inc(x),inc(y)
        assert all(sorted((u[0],v[0]))==sorted((c[0],d[0])) for u,v,c,d in zip(ix,iy,ia,ib))
        counts['electric_absorption']+=1
# Indexed adjacent commutations giving axial tree holonomy in 4d cubic bricks.
for l in range(2,7):
    for x in product(range(l),repeat=4):
        path=tuple(v for v,n in enumerate(x) for _ in range(n))
        for mu in range(4):
            if x[mu]+1==l:continue
            p=list(path+(mu,));q=len(p)-1;cost=0
            while q and p[q-1]>mu:
                p[q],p[q-1]=p[q-1],p[q];q-=1;cost+=1
            assert p==sorted(p) and cost==sum(x[mu+1:]) and cost<=3*(l-1)
            counts['axial_paths']+=1
# Ordered distinct choices avoid taking TV error once per spatial subset.
for n in range(4,24):
    for k in range(1,min(n//2,6)+1):
        for b in range(2*k,n+1):
            p=prod(Q(b-i,n-i) for i in range(k))
            assert p>=Q(b,2*n)**k
            counts['bad_sample']+=1
print('PASS', ' '.join(f'{k}={v}' for k,v in sorted(counts.items())), 'joint mass',Z,'signed cross',fg)
