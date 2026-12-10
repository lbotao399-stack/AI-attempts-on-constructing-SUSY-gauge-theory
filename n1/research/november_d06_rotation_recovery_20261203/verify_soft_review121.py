"""Independent R121 review: full-circle separator geometry, basiswise DFT, exact thermal high-gap and cross-scale checks. No equilibrium rate inferred."""
from fractions import Fraction as Q
from collections import Counter
K = Counter()

# Enumerate the *stored-link base labels* on either side of each wrapped boundary,
# testing maximal neighbourhoods (and hence all subsets) individually.
for R in (1,2,3,4):
    a=3*R+3
    for b in (2*a+5, 4*a+3, 5*a+2):
        N=7*b
        wall={t:((t+a)//b)%7 for t in range(N) if min(t%b,b-t%b)<=a}
        for x in range(N):
            A=[(x+j)%N for j in range(-R,R+1)]
            I={t//b for t in A if t not in wall}
            S={wall[t] for t in A if t in wall}
            assert I<={x//b} and S<={x//b,(x//b+1)%7}
            K['wrapped mark/read sets']+=1
        for k in range(7):
            I={t for t in range(N) if t not in wall and t//b==k}
            for shift in (-R,0,R):
                near={wall[(t+shift)%N] for t in I if (t+shift)%N in wall}
                assert near<={k,(k+1)%7}
                K['interior adjacency checks']+=1

# Spectral single-tone basis over F_1153, including DC, aliases with zero
# response, Nyquist bins and collisions; no author fixture or Fourier helper.
P=1153
g=next(z for z in range(2,P) if pow(z,576,P)!=1 and pow(z,384,P)!=1)
for N,b in ((96,3),(192,4),(288,6),(128,8)):
    B=N//b
    root=pow(g,1152//N,P)
    for k in range(N):
        z=pow(root,k,P); zz=pow(z,b,P)
        # Literal raw double counting of the triangle on a deterministic pure
        # complex character with conjugate-first covariance (= direction, not abs).
        u=sum(pow(z,(r+s)%N,P) for r in range(b) for s in range(b))*pow(b,-1,P)%P
        v=sum(pow(z,(-r-s)%N,P) for r in range(b) for s in range(b))*pow(b,-1,P)%P
        power=u*v*pow(b,-1,P)%P
        A=sum(pow(z,r-s if r>=s else N+r-s,P) for r in range(b) for s in range(b))*pow(b*b,-1,P)%P
        for l in {(k%B),0,(k+1)%B,B//2}:
            w=pow(root,b*l,P)
            spec=power*sum(pow((zz*pow(w,-1,P))%P,j,P) for j in range(B))%P
            assert spec==(N*A*A if (k-l)%B==0 else 0)%P
            K['cyclic one-tone alias cells']+=1

def nextx(x): return x*(4-x)
def scale_x(x,b):
    c=1-x/2
    l,r=Q(1),c
    for _ in range(1,b): l,r=r,2*c*r-l
    return 2*(1-r)
def calc(q,N,x,b):
    t=q**b; sb=(1-t)**2/t; s1=(1-q)**2/q
    y=[scale_x(j,b) for j in (x,nextx(x),nextx(nextx(x)))]
    assert 0<y[0]<y[1]<y[2]<2
    return (sb/(b*s1))*(1/t-t)*(1-q**N)*(y[1]-y[0])*(y[2]-y[0])/((sb+y[0])*(sb+y[1])*(sb+y[2]))
for b in (2,3,8,9,16):
  N=24*b
  for eps in (32,256,4096):
    x=Q(1,(eps*b)**2)
    for q in (Q(1,10**20),Q(1,1000),Q(1,4),Q(1,2),Q(b,b+1),Q(2*b,2*b+1),Q(10000*b,10000*b+1)):
      coarse=calc(q,N,x,b); fine=calc(q,N,x,1)
      assert 0<coarse<100*fine
      K['exact positive shape ratios incl ultra-large gap']+=1
      if q**b>=Q(1,3):
        assert Q(1,100)*fine<coarse
        K['exact low-gap lower comparisons']+=1
      # Time-domain damping at huge h: compare with the first surviving fine
      # exponent b+1 without ever constructing a positive equal-time box norm.
      if q==Q(1,10**20):
        assert coarse/(q**(b+1)*b**3*x*x)<1000
        K['surviving high-gap powers']+=1
print("PASS:",dict(K))
