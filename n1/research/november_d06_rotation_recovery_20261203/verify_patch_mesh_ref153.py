"""Independent R153 audit of endpoint cutoffs, disjoint-quotient geometry and center twist.
Use python3 -I -B verify_patch_mesh_ref153.py PINNED_SCOPE.
Toy scalar/lattice/finite group examples only, not Wilson law samples.
"""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv
from heapq import heappop,heappush
def pinner(directory):
    for name, expected in [
        ('pf_star151.md','a5b439eed4d333f04b443cf172765492fcc8580f'),
        ('pf_star_review151.md','699cb42b573d79208090515f07bf5cf2d74a4588'),
        ('sparse_decimation152.md','849bc703174446bfea8e008885dc37401b0a2650'),
        ('sparse_decimation_review152.md','0e503f84528773835b3fc028dcc8c21ea35e495a')]:
        b=(directory/name).read_bytes()
        assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==expected

def d(x,y,n):
    return min((x-y)%n,(y-x)%n)
def delta(x,sites,n):
    return min(d(x,y,n) for y in sites)
def gap_fixture():
    # Symmetric nearest-neighbor periodic matrix with one anti-periodic seam.
    # A varying onsite matrix is left untouched by simultaneous bond surgeries.
    n=60
    edits=((0,1),(15,),(30,31),(45,))
    ends=[set(y%n for e in ee for y in (e,e+1)) for ee in edits]
    sep=min(d(a,b,n) for i in range(len(ends)) for j in range(i) for a in ends[i] for b in ends[j])
    collar=3
    assert 2*collar+2<sep
    # Rational unit circle parametrization: localized value (2t)/(1+t^2), outside (1-t^2)/(1+t^2).
    q=[[F(0)]*n for _ in range(len(edits)+1)]
    for x in range(n):
        q[0][x]=F(1)
        for i,aset in enumerate(ends,1):
            t=max(F(0),1-F(delta(x,aset,n),collar))
            if t:
                q[i][x]=2*t/(1+t*t)
                q[0][x]=(1-t*t)/(1+t*t)
        assert sum(v[x]**2 for v in q)==1
    grad=max(sum((v[x]-v[(x+1)%n])**2 for v in q) for x in range(n))
    assert grad<1
    # test exact identities on basis all perturbation states, rather than a selected trial vector.
    diag=[F((-1)**x*(16+x%3),4) for x in range(n)]
    raw=[F((2+x%5)*(-1 if x==n-1 else 1),10) for x in range(n)]
    def hopp(mask):
        b=raw[:]
        for j,group in enumerate(edits):
            if (mask>>j)&1:
                for e in group:
                    b[e]=(-1)**e*F(3+e%6,12)
        return b
    def coeff(b,x,y):
        if y==(x-1)%n: return b[y]
        if y==(x+1)%n: return b[x]
        return diag[x] if x==y else 0
    count=0
    for mask in range(1<<len(edits)):
        star=hopp(mask)
        for i,vi in enumerate(q):
            local=hopp((mask&(1<<(i-1))) if i else 0)
            for x in range(n):
                for y in [(x-1)%n,x,(x+1)%n]:
                    # Operator identity H_* chi_i = H_i chi_i at every nonzero entry.
                    hs,hi=coeff(star,x,y),coeff(local,x,y)
                    assert hs*vi[y]==hi*vi[y]
                    assert (hi*vi[y]-vi[x]*hs)==hs*(vi[y]-vi[x])
                    count+=1
        # Independent norm bound via max row/col sums for off-diagonal part. Local H_i floor >=2.4.
        bmax=max(map(abs,star))
        g=min(map(abs,diag))-2*bmax
        assert g>=F(12,5)
        # direct sum commutator loss <=2 bmax sqrt(grad)<2bmax < g; hence useful positive lower bound.
        assert (2*bmax)**2*grad<g*g
    return count
def overlap_fixture():
    # Unequal cells on the torus; tensor-square normalization and one-step norm differences.
    n=29; anchors=(0,4,9,14,18,24); m=len(anchors)
    hats=[{} for _ in range(n)]
    for j,a in enumerate(anchors):
        nx=(j+1)%m; width=(anchors[nx]-a)%n
        for k in range(width):
            t=F(k,width); x=(a+k)%n
            hats[x][j]=(1-t*t)/(1+t*t)
            if t: hats[x][nx]=2*t/(1+t*t)
    for h in hats: assert sum(a*a for a in h.values())==1
    def weights(x):
        from math import prod
        return {tuple(a[0] for a in e):prod(a[1] for a in e)
                for e in product(*(hats[z].items() for z in x))}
    count=0
    for x0 in range(n):
        x=tuple((p*x0+p*p)%n for p in (1,3,5,7)); w=weights(x)
        for i in range(4):
            z=tuple((t+int(i==j))%n for j,t in enumerate(x)); u=weights(z)
            diff=sum((w.get(j,0)-u.get(j,0))**2 for j in w.keys()|u.keys())
            h,k=hats[x[i]],hats[z[i]]
            assert sum(a*a for a in w.values())==sum(a*a for a in u.values())==1
            assert diff==sum((h.get(j,0)-k.get(j,0))**2 for j in h.keys()|k.keys())
            count+=1
    # Simultaneous edited bonds need not be confined to disjoint enlarged hat supports.
    bonds=tuple(range(0,n,3)); rosters=[]
    for j in range(m):
        rosters.append({b for b in bonds if j in hats[b] or j in hats[(b+1)%n]})
        for b in bonds:
            for y in (b,(b+1)%n):
                assert b in rosters[j] or hats[y].get(j,0)==0
    assert max(map(len,rosters))<len(bonds)
    assert any(u&v for i,u in enumerate(rosters) for v in rosters[:i])
    return count,max(map(len,rosters)),len(bonds)
def quotient_fixture():
    n=71
    clusters=[{70,1,3},{15,16},{28,31,33},{49,51}]
    D=max(d(a,b,n) for C in clusters for a in C for b in C)
    L=min(d(a,b,n) for i,C in enumerate(clusters) for O in clusters[:i] for a in C for b in O)
    neighbors=[{(x-1)%n:1,(x+1)%n:1} for x in range(n)]
    for C in clusters:
        for a in C:
            for b in C:
                neighbors[a][b]=0
    count=0; shortened=0
    for x in range(n):
        val=[10**8]*n; val[x]=0; h=[(0,x)]
        while h:
            lo,a=heappop(h)
            if val[a]!=lo: continue
            for b,w in neighbors[a].items():
                if lo+w<val[b]: val[b]=lo+w; heappush(h,(lo+w,b))
        for z in range(n):
            assert L*max(0,d(x,z,n)-D)<=(L+D)*val[z]
            shortened+=(val[z]<d(x,z,n));count+=1
    assert shortened>0
    return count,shortened
def center_fixture():
    # Each of four integrated patches sees one external pair; pure exterior loops may all change.
    # Finite Z4 toy: retained center shift +2 leaves all parity (adjoint proxy) readers unchanged.
    base=(1,2,0,1,3); states=list(product(range(4),repeat=4))
    plaquette=(7,3,2,5)
    def density(s,y):
        from math import prod
        # non-product center-invariant matter linkages, including dense exterior information.
        matter=1+sum((j+1)*((s[j]+s[(j+2)%4]+y[(j+3)%5])%2) for j in range(4))
        a=prod(plaquette[(s[j]+y[j]-y[j+1])%4] for j in range(4))
        pure=plaquette[y[0]]*prod(plaquette[(y[j]+y[(j+2)%5])%4] for j in range(5))
        return matter*a*pure
    orig={s:density(s,base) for s in states}
    norm=lambda a:tuple(F(v,sum(a)) for v in a)
    neq=0;eq=0;pure_nonunit=0
    for mask in product((0,1),repeat=5):
        dest=tuple((u+2*m)%4 for u,m in zip(base,mask))
        A={j for j in range(4) if mask[j]!=mask[j+1]}
        new={s:density(s,dest) for s in states}
        if not A:
            assert norm(list(orig.values()))==norm(list(new.values()))
        for i in range(4):
            for other in product(range(4),repeat=3):
                fiber=[other[:i]+(a,)+other[i:] for a in range(4)]
                same=norm([orig[s] for s in fiber])==norm([new[s] for s in fiber])
                if i not in A: assert same;eq+=1
                else: neq+=not same
        if not A and list(orig.values())!=list(new.values()): pure_nonunit+=1
    assert neq>0 and eq>0 and pure_nonunit>0
    return eq,neq,pure_nonunit
if __name__=='__main__':
    pinner(Path(argv[1])); print('four exact input blobs; matrix entry checks',gap_fixture(),
    '; 4D overlapping-hat edges / maximum local / total changed',overlap_fixture(),
    '; torus distance pairs and strictly shortened pairs',quotient_fixture(),
    '; unaffected/changed conditional center kernels and nontrivial pure cancellations',center_fixture())
