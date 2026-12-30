21:34 UTC exact Gaussian-rational fixture PASS r=1,n=2 and r=2,n=3. Checks WJ-real pairing sign, positive paired coefficients, square at positive and signed weights, complementary full coefficient, factorial-selected bound, all-mode sum equals complete physical same weighted selected Gram, and weighted moment interpolation. This is finite sanity fixture, not general/native proof; no score. Related unreplayed exact sources in `B7-actual-all-label-minor-physical-mode-height-cap432-draft-dec30.md`.

06435ea336a5a910d927e0488e317474c6d0d413971e177b53e8ee82dc862deb  b1-native432/check_actual_physical_paired_minor432.py
"""Exact Gaussian-rational fixture for actual W_I doubled-row orientation,
whole-label coefficient and weighted selected same-row Gram identities.
Not a proof for arbitrary rows and never a native Lean receipt."""
from sympy import I, Matrix, eye, zeros, symbols, expand, conjugate, factorial, Rational, simplify
from itertools import combinations
from math import prod
from functools import lru_cache
def J(r):
 return Matrix(2*r,2*r,lambda i,j: (1 if i%2==0 else -1) if j==i^1 else 0)
def drows(U):
 W=zeros(2*U.rows,U.cols)
 for i in range(U.rows):
  W[2*i,:]=U[i,:]
  W[2*i+1,:]=U[i,:].conjugate()*J(U.cols//2)
 return W
def pick(W,S):
 return W.extract([2*s+b for s in S for b in (0,1)],range(W.cols))
def norm2(z):
 return simplify(z*conjugate(z))
def dmeasure(U,S,w,r):
 U2=U.extract(S,range(U.cols))
 W=drows(U2)
 # Complete paired mode selected row Gram, determinant of square root
 # weighted quaternionic pairs equals product w times raw full paired determinant.
 return simplify(sum(pick(W.conjugate().T, A).det()*prod(w[q] for q in A)
                    for A in combinations(range(U.cols//2),r)))
for r,n in [(1,2),(2,3)]:
 U=Matrix(2*r,2*n,lambda i,j: (i*j+2*i+j+3)%7-3+I*((i+1)*(j+4)%5-2))
 Slist=list(combinations(range(2*r),r)); Alist=list(combinations(range(n),r))
 x=symbols('x:'+str(2*r)); w=[Rational(j+1,2) for j in range(n)]
 Wfull=drows(U)
 assert Wfull*J(n)==J(2*r)*Wfull.conjugate()
 all_label_prod=prod(x)
 DM={S:0 for S in Slist}; sum_norm2=0
 for A in Alist:
  U_A=U.extract(range(U.rows),[2*j+b for j in A for b in (0,1)])
  W=drows(U_A)
  D={S:simplify(pick(W,S).det()) for S in Slist}
  assert all(z.is_real and z>=0 for z in D.values())
  p=sum(D[S]*prod(x[i] for i in S) for S in Slist)
  # Check determinant polynomial identity at exact positive and signed weights,
  # plus weighted coefficient directly from complete paired row selectors.
  for a in [list(range(1,2*r+1)),[-1 if j%2 else 3 for j in range(2*r)]]:
   Q=Matrix.diag(*[a[j] for j in range(2*r) for b in(0,1)])
   assert simplify((W.conjugate().T*Q*W).det()-(p.subs(dict(zip(x,a))))**2)==0
  c=expand(p*p).coeff(all_label_prod)
  assert c==sum(D[S]*D[tuple(j for j in range(2*r) if j not in S)] for S in Slist)
  assert norm2(U_A.det())<=factorial(2*r)*c
  for S in Slist: DM[S]+=D[S]*prod(w[j] for j in A)
  sum_norm2+=norm2(U_A.det())
 for S in Slist:
  assert simplify(DM[S]-dmeasure(U,list(S),w,r))==0
  D0=dmeasure(U,list(S),[1]*n,r); D2=dmeasure(U,list(S),[q*q for q in w],r)
  assert 0<=DM[S]**2<=D0*D2
 print(f"PASS r={r}, n={n}: actual WJ-real orientation; nonnegative D; paired square; full complementary coefficient; literal selected factorial bound; summed same weighted Gram; moment interpolation.")
