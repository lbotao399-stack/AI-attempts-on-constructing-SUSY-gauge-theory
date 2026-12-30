# AP Pfaffian polarization: matched finite constant (Dec 27)

This supplements np-overlap-Pfaffian-vacuum-polarization-dec27.md. Research-only, one charged spin sector of literal overlap Majorana determinant. Define r_N=−[t²]logPf/(4[t²]S_W), with k=2π/N along e4, transverse link e1 cosine midpoint. The conventional beta Wilson ratio equals 4r_N. A=1/(6π²).

The finite mode formula defines the local spin-trace density F(p,k)=L2_density(p,k;e1)−L2_density(p,k;e4), both branches and all seagull/sign blocks retained. Exact longitudinal gauge invariance gives L2(e4)=0. The formal two-branch extension at k=0 satisfies Σ_p F(p,0)=0 by permutation symmetry; it is not the actual constant-link mode. Thus
r_N = (k²/hat k²)(1/N⁴) Σ_AP J(p,k), J=−4(F(p,k)−F(p,0))/k².
Here hat k=2 sin(k/2), k²/hat k²=1+O(k²).

## Hard and soft functions
j(p)=−2 ∂²_k F(p,0) (equivalently −4 times Taylor k² coefficient), analytic away p=0. Its leading homogeneous symbol is
j0(p)=8/|p|⁴[(p1²−p4²)(4p4²/|p|⁴−1/|p|²)+2p4²/|p|²].
This has angular average 4/(3|p|⁴), since spherical averages p4²/p²=1/4, p1²p4²/p⁴=1/24, p4⁴/p⁴=1/8. j−j0=O(|p|^-3), because D2 contribution uses gapped sign, while leading inverse D∼−2i slash p/p² and D1∼iγ_a/4. All irrelevant terms gain one power or are less singular. j is a completely defined signed finite spin-matrix expression, not an application of continuum gauge physics.

Soft AP variable u=p/k∈(Z+½)^4. The rescaled J has pointwise limit k⁴ J(ku,k)=j_s(u), where
j_s(u)=8{(1/2)Σ_{s=±1}(u1²−u4²−su4)/[|u|²|u+se4|²]−(u1²−u4²)/|u|⁴}.
Both ± terms must be retained. This comes directly from −2 times continuum leading bubble density. None of u,u±e4 vanish on AP grid. For |u|≫1 use symmetric Taylor to obtain j_s(u)=j0(u)+O(|u|^-6). This is absolutely summable remainder in dimension four; contrast the individually log-divergent homogeneous terms.

Define two convergent constants:
C_h = ∫_{[-π,π]^4} [j(p)−j0(p) 1_{|p|<1}] d⁴p/(2π)^4,
C_s = lim_{R→∞} [(2π)^−4 Σ_{u∈(Z+1/2)^4, |u|<R} j_s(u)−A log R].
Existence of C_s: split j_s−j0 absolutely summable, then compare j0 sum over unit half-grid cubes to its integral on annulus; error tail is O(R^-1) from derivative O(|u|^-5) and boundary cells within O(1) of sphere. Integral angular coefficient A. Therefore
lim_{N→∞}(r_N−A log N)=C_h+C_s−A log(2π).

Proof: fix 0<δ<1 and R≫1. Hard shell |p|≥δ converges by Riemann sums to ∫j. Soft |p|<Rk consists of finitely many fixed AP u and converges to (2π)^−4 Σj_s. In intermediate shell Rk≤p≤δ, replace J by j0 with error after summing O(δ + R^-2): gapped lattice minus continuum derivative term bounded C|p|^-3, and symmetric Taylor homogeneous remainder O(k² |p|^-6), whose radial integral gives O(R^-2). For fixed δ,R and N→∞, sum j0 in intermediate shell equals A log(δ/(Rk))+O(R^-1), by unit-cell comparison in u. Combine, let R∞ then δ→0; since k=2π/N and k²/hatk²→1 faster than 1/logN, the formula follows. Bound uses AP points including p±k; all remain nonzero. No full gauge measure or physical matching.

## Numerical soft constant
Deterministic sharp cutoff sums (not interval-certified limits):
R=4,8,16,24,32,40 gives C_s(R) = .0066776932059657915, .006779876404320401, .0067760837551982395, .006773684192324894, .0067706450524009296, .006774239395132886.
The absolutely summable difference (2π)^−4 Σ(j_s−j0) separately stabilizes to −.02588929846 at R40, with sharp-boundary discrepancy in j0 part responsible for oscillation. Rigorous O(R^-1) tail from cell bound, constant not optimized.

## Hard quadrature
Use reflection-even integrand (verified random reflection max difference5.55e−17; analytic by spin Pin conjugation and k↔−k, a squared). Positive orthant split into four maximum-coordinate sectors p=r v with one v_mu=1, remaining three in [0,1], r in [0,π]. Split at r=1/|v| exact sphere subtraction, Jacobian r³. Tensor Gauss each radial region. Numerical derivative Richardson at k=ε|p| and half, plus stable inverse D0^-1=I−i slash sin/(ω+m), evaluating denominator as Σsin²/(ω−m) when m<0. This is empirical quadrature/derivative convergence, not interval bound.

Reproduction code:

```python
import numpy as np,math
def soft(R):
 n=np.arange(-R,R)+.5
 y,z,t=np.meshgrid(n,n,n,indexing='ij');sumv=0.;sum0=0.;diff=0.;M=0
 for x in n:
  w=x*x+y*y+z*z+t*t; mask=w<R*R
  w=w[mask];a=x*x-t[mask]**2;b=t[mask]
  J=8*(.5*((a-b)/(w*(w+2*b+1))+(a+b)/(w*(w-2*b+1)))-a/w**2)
  J0=8/w**2*((a)*(4*b*b/w**2-1/w)+2*b*b/w)
  sumv+=np.sum(J);sum0+=np.sum(J0);diff+=np.sum(J-J0);M+=len(w)
 A=1/(6*np.pi**2)
 return M,sumv/(2*np.pi)**4-A*np.log(R),sum0/(2*np.pi)**4-A*np.log(R),diff/(2*np.pi)**4
for R in [4,8,16,24,32,40]:
 print(R,soft(R),flush=True)

```

```python
import numpy as np,itertools,sys
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1])
def tr(x):return np.trace(x,axis1=-2,axis2=-1)

def free(p):
 m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]]
 # stable inverse D=(I+ A/ω)/2, inverse=I−iγ sin/(ω+m); avoid near p=0 subtraction
 h=np.where(m<0,np.sum(np.sin(p)**2,1)/(w-m),w+m)
 Di=I-1j*np.einsum('pa,aij->pij',np.sin(p)/h[:,None],G)
 return w,P,Di
def integrand(p,k,a):
 w,P,Di=free(p);a=np.asarray(a)
 C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
 S1sq=np.zeros_like(C);comm=np.zeros_like(C);bubble=np.zeros(len(p),complex)
 for s in [-1,1]:
  shift=np.zeros_like(p);shift[:,3]=s*k;wq,Pq,Dq=free(p+shift);mid=p+shift/2
  B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
  Z=(P[0]@B@Pq[1]+P[1]@B@Pq[0])*2/(w+wq)[:,None,None];Zd=Z.conj().swapaxes(-1,-2)
  S1sq+=Z@Zd;comm+=B@Zd-Z@B.conj().swapaxes(-1,-2);bubble+=tr(Di@ch@Z@Dq@ch@Zd)/4
 sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None];diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2;off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
 return (tr(Di@ch@(sea+diag+off))/2-bubble/2).real
def F(p,k):return integrand(p,k,[1,0,0,0])-integrand(p,k,[0,0,0,1])
def hard(N,eps):
 x,w=np.polynomial.legendre.leggauss(N);x=(x+1)/2;w=w/2
 u=np.array(list(itertools.product(x,repeat=3)));W=np.prod(np.array(list(itertools.product(w,repeat=3))),1);tot=0.
 for mu in range(4):
  v=np.insert(u,mu,1,axis=1);rad=1/np.sqrt(np.sum(v*v,1))
  for outer in [False,True]:
   lo=rad if outer else np.zeros(len(v));hi=np.pi*np.ones(len(v)) if outer else rad
   for xi,wi in zip(x,w):
    r=lo+(hi-lo)*xi;p=v*r[:,None];ww=W*(hi-lo)*wi*r**3
    P=np.sum(p*p,1);B=p[:,3]**2;AA=p[:,0]**2-B
    J0=8/P**2*(AA*(4*B/P**2-1/P)+2*B/P)
    base=F(p,np.zeros(len(p)));dh=eps*np.sqrt(P);j1=-4*(F(p,dh)-base)/dh**2;j2=-4*(F(p,dh/2)-base)/(dh/2)**2;j=(4*j2-j1)/3
    tot+=np.sum(ww*(j if outer else j-J0))
 return 16*tot/(2*np.pi)**4
for N in [6,8,10,12,16]:
 h=hard(N,.02);print(N,h,'C',h+.006774- np.log(2*np.pi)/(6*np.pi**2),flush=True)

```

## Improved soft constant via cube cells
Use cube |u|_∞<R with integer R; this is exact union of unit AP cells. For homogeneous j0, compare each midpoint to integral with error O(|u|^-6) (odd first derivative integrates zero), hence normalized cube log-subtracted sum converges with O(R^-2) tail rather than sharp-sphere O(R^-1). Difference between cube and sphere limits is exact shape integral S=(2π)^−4 ∫_{S³} j0(n) log(1/max|n_mu|)dΩ; equivalently positive orthant maximum sectors 16 Σ_mu ∫_{[0,1]^3} j0(v) log|v| d³v/(2π)^4. Gauss 8/16/24/32 gives S=.007009573322945891,.007009573171932219,.0070095731719322174,.007009573171932215. Cube-derived C_s(R), after subtracting S, at R=4,8,16,24,32,40,48: .006892271261246542,.006803177945480384,.006780110579971044,.006775803089746979,.006774292811353605,.0067735933011465275,.006773213196337497. Empirical leading R^-2 Richardson gives .00677234972745 (32/40) and .00677234932177 (40/48), not interval certified. The improved C_s estimate is .0067723493. Code follows.
```python
import numpy as np
def softcube(R):
 n=np.arange(-R,R)+.5
 y,z,t=np.meshgrid(n,n,n,indexing='ij');sumv=0.
 for x in n:
  w=x*x+y*y+z*z+t*t;a=x*x-t*t;b=t
  J=8*(.5*((a-b)/(w*(w+2*b+1))+(a+b)/(w*(w-2*b+1)))-a/w**2)
  sumv+=np.sum(J)
 return sumv/(2*np.pi)**4-np.log(R)/(6*np.pi**2)
def shape(N):
 import itertools
 x,w=np.polynomial.legendre.leggauss(N);x=(x+1)/2;w=w/2;u=np.array(list(itertools.product(x,repeat=3)));W=np.prod(np.array(list(itertools.product(w,repeat=3))),1);tot=0.
 for mu in range(4):
  v=np.insert(u,mu,1,axis=1);P=np.sum(v*v,1);B=v[:,3]**2;AA=v[:,0]**2-B
  J0=8/P**2*(AA*(4*B/P**2-1/P)+2*B/P);tot+=np.sum(W*J0*.5*np.log(P))
 return 16*tot/(2*np.pi)**4
for n in [8,16,24,32]:print("shape",n,shape(n),flush=True)
sh=shape(32)
for R in [4,8,16,24,32,40,48]:
 c=softcube(R);print(R,c,c-sh,flush=True)

```

Final hard Gauss n=6,8,10,12,16 gives C_h=−.021807876228855695,−.021671059023551716,−.021677285557766258,−.021677402277123982,−.021677350497486092. All quadrature runs exit0; no active jobs. Combining n16 C_h and improved soft Richardson C_s=.006772349321771517 yields C=-0.04594098113533163 (g^-2 action convention), conventional Wilson beta constant 4C=-0.1837639245413265. These are empirical numerical estimates of the rigorously convergent representation, not interval-certified accuracy. N40 raw log residual −.0457264344 shows finite-size correction remains around 2.15e−4.
