"""R118 independent exact test of the global signed Ward test, not of the ensemble.

1. Real finite Fejer/collar resolvent computed in Fourier coordinates for
   N=12 and a genuine one-time removed collar. No floating operations.
2. Anisotropic but hypercubic exact mock tensor to discriminate the actual
   two-bin signs, including failure when the axis reproducers are not common.
3. A different, constructive stride-Hermite dual on Q(zeta_12). Positive
   forward and returning gap functionals are actual finite exponential
   weights at fixed physical Nh=-12 log r, on multiple period sequences.
"""
from fractions import Fraction as F
from itertools import product
import sympy as sp

N=12
fr=F

def freq(n):
    return min(n, N-n)

def fejer(j,n):
    return max(F(0), 1 - F(freq(n), j))

def single(f,l=2):
    # Normalized frequency coordinates, sum f_n = input at t=0.
    z=[2*fejer(2*l,n)-fejer(l,n) for n in range(N)]
    k0=sum(z)/N
    assert k0==F(3*l,N)<1 # t=0 kernel of 2 Fejer_{2l} - Fejer_l
    s=sum(a*b for a,b in zip(f,z))
    u=[a+s/(N*(1-k0)) for a in f] # (I-E T)^-1
    q=[(1-zn)*un for zn,un in zip(z,u)]
    p=[a-b for a,b in zip(f,q)]
    assert all(un-sum(zn*uu for zn,uu in zip(z,u))/N==fn
               for un,fn in zip(u,f))
    return p,q

def basis(k):
    return [F(i==k%N) for i in range(N)]

def rev(v):
    return [v[-i%N] for i in range(N)]

def wave(k):
    return [(a+b)/2 for a,b in zip(basis(k),basis(-k))]

def collar():
    n=0
    for l in (1,2):
        for a in range(1,N+3):
            for b in range(1,N+1):
                f=[F((a*i+b*i*i+3*a+4*b)%23-11,7) for i in range(N)]
                p,q=single(f,l)
                assert sum(p)==0
                assert all(q[k]==0 and p[k]==f[k] for k in range(N) if freq(k)<=l)
                assert list(map(sum,zip(p,q)))==f
                assert rev(p)==single(rev(f),l)[0]
                g=f.copy(); g[0]-=sum(g) # separated input (t=0 excluded)
                assert sum(single(g,l)[1])==0
                n+=1
    return n

def msigned(ls):
    # Compute true transformed axis cos terms exactly on the 4-torus.
    # C-hat_{ab,cd} = s_ab s_cd (real Fourier-positive test covariance).
    one=[single(basis(0),l)[0] for l in ls]
    tone=[single(wave(1),l)[0] for l in ls]
    moment={}
    count=0
    for axis in (0,1):
        rows=[tone[j] if j==axis else one[j] for j in range(4)]
        supports=[[(i,val) for i,val in enumerate(row) if val] for row in rows]
        keys=[(1,0,1,0),(0,1,1,0),(0,0,0,0),(1,1,1,1),
              (0,0,1,0),(1,0,0,0),(2,3,1,0)]
        out=[F(0)]*len(keys)
        for data in product(*supports):
            k=[v[0] for v in data]
            w=[0 if j in (0,N//2) else j if j<N//2 else j-N for j in k]
            weight=data[0][1]*data[1][1]*data[2][1]*data[3][1]
            for wj in w: weight*=1+wj*wj
            # Even under k->-k, cyclic translations exact. Not assumed radial.
            def st(a,b):
                return w[a]*w[b] + (a==b)*(2+w[a]**2)
            for j,(a,b,c,d) in enumerate(keys):
                out[j]+=weight*(st(a,b)*st(c,d))
        for k,v in zip(keys,out): moment[axis,k]=v
        count+=len(keys)
    for ax in (0,1):
        for k in [(0,0,1,0),(1,0,0,0),(2,3,1,0)]:
            assert moment[ax,k]==0
    # preferred i=0, p=(u*,0,0), u*=2pi/12, v1/k*=1,
    # lambda at bins x and y is respectively 1 and 3.
    A=moment[1,(1,0,1,0)]; Ar=moment[0,(0,1,1,0)]
    C=moment[0,(0,0,0,0)]; D=moment[1,(1,1,1,1)]
    kappa=3
    dBx=A-C; dBy=A-kappa*C
    dCx=D-Ar; dCy=D-kappa*Ar
    raw=-kappa*dBx+dBy+dCx-dCy
    assert raw==(kappa-1)*(Ar-A)
    return raw,count

def tone_test():
    ct=0
    for k in [(1,1,-2,0),(2,1,-2,0),(1,0,0,0),(2,0,0,0)]:
        for sign in (-1,1):
            p=[single(basis(sign*m))[0] for m in k]
            assert p[0][0]==0 # sum over t, eigenvalue ties
            for tri in product(range(-2,3),repeat=3):
                prod=p[1][tri[0]%N]*p[2][tri[1]%N]*p[3][tri[2]%N]
                assert prod==int(tri==tuple(sign*n for n in k[1:]))
                ct+=1
    return ct

K=sp.QQ.cyclotomic_field(12)
zeta=K.unit
zero,one=K.zero,K.one
def rat(n,d=1):
    return K.convert(sp.Rational(n,d))
def padd(a,b):
    c=[zero]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return c
def pmul(a,b):
    c=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def eval_poly(a,x):
    v=zero
    for c in reversed(a):v=v*x+c
    return v

def interp(ys,M,rs,s):
    # Non-sym output z^d g(z^d), period 12d, g = H * Lagrange.
    freqs=list(range(-M,M+1))
    z=[zeta**((-n)%12) for n in freqs]
    H=[one]
    for r in rs:
        for a in (r,one/r):
            for _ in range(s+1):H=pmul(H,[-a,one])
    b=[zero]
    for m,x in enumerate(z):
        p=[one]
        den=eval_poly(H,x)*x
        for j,y in enumerate(z):
            if j!=m:
                p=pmul(p,[-y,one]); den*=x-y
        assert den!=zero
        b=padd(b,[c*ys[freqs[m]]/den for c in p])
    g=pmul(H,b)
    assert len(g)<=11
    return [zero]+g+[zero]*(11-len(g))

def stride():
    ck=0; nonstatic=0
    for M,s,rr in [(2,1,[(4,5)]),(1,1,[(3,4),(4,5)]),(2,0,[(3,4),(4,5)])]:
        rs=[rat(*p) for p in rr]
        for freq in range(-M,M+1):
            yy={n:rat(int(n==freq)) for n in range(-M,M+1)}
            out=interp(yy,M,rs,s)
            b=interp({n:yy[-n] for n in yy},M,rs,s)
            out=[(v+b[-j%12])*rat(1,2) for j,v in enumerate(out)]
            assert out[0]==zero
            for d in (3,7): # actual N=12d and t=jd; h=-log(r)/d; Nh fixed.
                nbox=12*d
                for n in yy:
                    v=sum((a*zeta**((-j*n)%12) for j,a in enumerate(out)),zero)
                    assert v==yy[n]
                    ck+=1
                for r in rs:
                    for s0 in range(s+1):
                        fw=sum((a*rat(j*d,nbox)**s0 * r**j for j,a in enumerate(out)),zero)
                        bw=sum((a*rat(nbox-j*d,nbox)**s0 * r**(12-j) for j,a in enumerate(out)),zero)
                        assert fw==zero and bw==zero
                        ck+=2
                # Not a fixed-interval gap suppression nor zero transfer amplitude:
                # another positive gap leaves a nonzero pure tone in general.
                other=rat(5,7)
                fwd_other=sum((a*other**j for j,a in enumerate(out)),zero)
                if freq!=0 and fwd_other!=zero:
                    nonstatic+=1
    assert nonstatic>0
    return ck,nonstatic

if __name__=='__main__':
    c=collar(); good,ng=msigned((2,2,2,2)); bad,nb=msigned((2,1,2,2))
    assert good==0
    assert bad!=0, "axis swap should not persist for unequal operators"
    v=tone_test(); z,n=stride()
    print(f"{c} exact rank-one Fejer/collar resolvents; {ng+nb} tensor moments incl one unequal-axis veto;"
          f" {v} exact transverse forcing checks; {z} confluent stride Fourier/forward-return moments; "
          f"{n} nonzero off-node witnesses on true physical gap grids. All finite fixtures only.")
