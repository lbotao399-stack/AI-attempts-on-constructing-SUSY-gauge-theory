"""Finite exact diagnostics for Tilt and Applications. No physical law is sampled."""
from fractions import Fraction as Q
from itertools import combinations, product
import sympy as s


def step(x,i):
    return tuple(v+int(i==j) for j,v in enumerate(x))


def patch():
    # Include tree and tangential boundary links.
    cases = 0
    for n in (1,2,3,4):
        points = list(product(range(n+1), repeat=4))
        edges = [(x,i) for x in points for i in range(4) if x[i]<n]
        faces = [((x,i),(step(x,i),j),(step(x,j),i),(x,j))
                 for x in points for i,j in combinations(range(4),2) if max(x[i],x[j])<n]
        assert len(faces) == 6*n*n*(n+1)**2
        for seed in (2,3,5):
            a = {e:(k*seed+k*k+5)%17-8 for k,e in enumerate(edges)}
            cod = dict.fromkeys(edges, 0)
            total = 0
            for loop in faces:
                b = sum(c*a[e] for e,c in zip(loop,(1,1,-1,-1)))
                total += b*b
                for e,c in zip(loop,(1,1,-1,-1)):
                    cod[e] += b*c
            assert 0 < total == sum(cod[e]*a[e] for e in edges)
            assert total**2 <= sum(x*x for x in cod.values())*sum(x*x for x in a.values())
            cases += 1
    t = s.symbols('t')
    assert (6*s.cos(t/2)).diff(t,2).subs(t,0)==-s.Rational(6,4)
    print('A1 internal cubical cochain and Wilson force tests',cases)


def bins():
    w = Q(1,32)
    checks = 0
    for k in range(65):
        y = k*w
        l = (k-1).bit_length() if k else 0
        lo = w*2**l/4 if l else Q(0)
        hi = 2*w*2**l
        assert lo <= y <= hi
        assert max(y*y,w*w)/4**l >= w*w/4
        for i in (0,1,-1,2,-2,4,-4,15,-15,32,-32,127,-127):
            z = i*w
            if not lo <= abs(z) <= hi:
                assert max(abs(z),y) <= 2*abs(z-y)
            for a in (lo,-lo,hi,-hi):
                if not lo/2 <= abs(z) <= hi*2:
                    assert max(abs(z),abs(a)) <= 2*abs(z-a)
            checks += 1
    print('M4-M5 paired window checks including zero and endpoints',checks)


def charge():
    count = 0
    for x in product(range(4),repeat=6):
        t = [sum(b for b in x if b>=a) for a in x]
        for M in range(18):
            assert sum(a for a,ti in zip(x,t) if ti<=M) <= M
            count += 1
    for x,y,e in product(range(9),repeat=3):
        if x<=2*y+2*e:
            assert x<=2*y*int(y*4>=x)+4*e
    # No relative spectral gap is available without the enlarged band.
    eps = Q(1,10**9)
    assert 2+eps > 2*abs((2+eps)-2)
    # Counting strictly larger entries without their ties fails.
    assert sum(1 for _ in range(4) if sum(1 for b in (1,)*4 if b>1)<=1)>1
    print('M6-M7 cumulative allocations, with two traps',count)


def endpoint():
    # Complex paired matrices with unequal graph norms. At y=0
    # both physical graph normalizations must divide out.
    I = s.eye(2)
    X = s.I*s.Matrix([[0,1],[1,0]])
    Z = s.I*s.diag(1,-1)
    checks=0
    for u,v in ((1,2),(2,3),(-1,4),(3,-2)):
        B = u*X/11
        C = v*Z/13
        S = I.col_join(-C)
        T = I.col_join(-B.H)
        assert S.H*S != T.H*T
        A = (B*C).row_join(B).col_join(C.row_join(I))
        assert A*S == s.zeros(4,2) and A.H*T == s.zeros(4,2)
        ns=(S.H*S)[0,0]
        nt=(T.H*T)[0,0]
        def score(k,U,V):
            return s.trace(U.H*k*k*U)*s.trace(V.H*k*k*V)
        marks = [s.diag(i,i,5-i,5-i)/5 for i in (1,2,3,4)]
        x = [score(k,S,T) for k in marks]
        z = [score(k,S/s.sqrt(ns),T/s.sqrt(nt)) for k in marks]
        for a,b in zip(x,z):
            assert a/sum(x)==b/sum(z)
        for y in (0,s.Rational(1,8),s.Rational(1,2)):
            F = A+s.diag(y,y,0,0)
            assert F.det()==y*y
            if y:
                assert F.inv()==s.diag(0,0,1,1)+S*T.H/y
            checks+=1
    for w,y,d in product((Q(1,16),Q(1,32)),(Q(0),Q(1,32),Q(1,8)),range(32)):
        assert max(w*w,y*y)/(1+y*d)>=w*w/(1+w*d)
    print('A3-A4 paired endpoint and singular graph checks',checks)


def trace_windows():
    checks = 0
    for j in range(4,13):
        w = Q(2,2**j)
        kset = range(j+1)
        windows = [(2**k*w/8 if k else 0,4*2**k*w) for k in kset]
        for x in [Q(d,2**h) for d in (1,3,5,7) for h in range(3,j+8)]:
            charge = sum(Q(1,4**k) for k,(lo,hi) in enumerate(windows) if lo<=x<=hi)
            assert charge <= Q(4,3)*min(1,16*w*w/(x*x)) <= Q(64,3)*min(1,w*w/(x*x))
            checks+=1
    # Mask comparisons must persist on the actual endpoint.
    for start,delta,step in product(range(-6,7),range(4),range(-3,4)):
        if abs(step)<=delta:
            assert (start>=delta)<=(start+step>=0)<=(start>=-delta)
    assert not ((0>=0)<=(-1>=0))  # no buffer
    # Clipping identity in the local integral, including the tie x=w.
    heights = 0
    for j in range(3,10):
        w = Q(1,2**j)
        for k in range(1,2**j+1):
            x = k*w
            integral = w*w*(1/max(x,w)**2-1)
            assert w*w+integral == min(1,w*w/x**2)
            heights+=1
    print('A8 cumulative hard trace identity',heights)
    print('A5-A7 clipped competitor sums and buffered mask tests',checks)



def reverse():
    # Finite group check of the reindexing only. The density and
    # target are both correlated functions of the three coordinates.
    size,cost=0,0
    fields=list(product(range(7),repeat=3))
    def q(u):
        return (u[0]+1)*(u[1]+2)+u[2]**2
    def mass(u,e):
        return Q(1+u[e],3+sum(u))
    for e in range(3):
        for u in fields:
            for t in (0,1,2):
                v = list(u)
                v[e]=(v[e]+t)%7
                if u[e]==(sum(u)-u[e])%7:
                    cost+=q(v)*mass(v,e)
            back = sum((u[e]-t)%7==(sum(u)-u[e])%7 for t in (0,1,2))
            assert back<=1
            size+=q(u)*mass(u,e)*back
    assert cost==size<=sum(q(u) for u in fields)
    print('M8-M10 reindexing with correlated endpoints',len(fields))


if __name__=='__main__':
    patch()
    bins()
    charge()
    endpoint()
    reverse()
    trace_windows()
