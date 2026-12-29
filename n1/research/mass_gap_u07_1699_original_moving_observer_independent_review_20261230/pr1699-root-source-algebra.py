from fractions import Fraction as F
import sympy as S
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from subprocess import check_output
import re
I=S.eye(6); Z=S.zeros(6); rat=S.Rational
# Three true GW real two-dimensional blocks including exact zero.
J=S.Matrix([[0,1],[-1,0]])
heights=[0,rat(3,5),rat(4,5)]
D=S.diag(*[c*c*S.eye(2)+c*S.sqrt(1-c*c)*J for c in heights])
H=D.T*D; h=rat(1,2); E=S.diag(1,1,0,0,0,0)
A=H*(H+h*h*I).inv(); C=S.diag(J,J,J)
def psd(X):
  # exact principal minors, no floating eigensolver
  return all(X.extract(k,k).det()>=0 for r in range(1,X.rows+1) for k in combinations(range(X.rows),r))
count=0
for c,s in [(rat(12,13),rat(5,13)),(rat(24,25),rat(7,25)),(rat(40,41),rat(9,41))]:
 for idx in [2,4]:
  # keep the paired low slot mixed with a true high slot
  V=S.zeros(6,2)
  for j in range(2):V[j,j]=c;V[idx+j,j]=s
  P=V*V.T; Q=I-P
  assert psd(Q*A*Q-Q/4);count+=1
  AQ=Q*A*Q
  # pseudoinverse by invertible block regularization
  G=(AQ+P).inv()-P
  T=I-Q*G*Q*A
  assert T*Q==Z and P*T==P and T*E==E;count+=3
  assert psd(25*I-T*T.T);count+=1
  for m in [rat(1,7),rat(1,17),rat(3,100)]:
   Dm=m*I+(1-m)*D; K=(I-D)*Dm.inv()
   for Kx in [K,Dm.inv()]:
    assert psd(4/h**2*I-(I-T)*Kx*Kx.T*(I-T).T);count+=1
   for k in range(3):
    Ec=S.zeros(6)
    Ec[2*k,2*k]=Ec[2*k+1,2*k+1]=1
    got=(T*V)*(V.T*Ec*K*C.inv()*V)*(T*V).T
    want=T*Ec*K*C.inv()*T.T
    assert got==want;count+=1
print('PASS',count,'exact noncommuting low/high, compression, Gram, and row-error checks')
# Exact package links to same original predecessor sources on main, where paths are files.
repo='.'; sci='d773030182e7375a5b4a6ad6c15dd214901c8e85'; base='ba64a1944b343e59a89f1c3bd82b450d1ce49f5e'
root=Path('n1/research/overlap_adjoint_20261205/MovingObserver')
from posixpath import normpath
paths=set()
for f in root.glob('*.md'):
 for u in re.findall(r'\]\(([^)]+)\)',f.read_text()):
  if u.startswith(('http:','https:','#')):continue
  p=normpath('n1/research/overlap_adjoint_20261205/MovingObserver/'+u.split('#')[0])
  if p and 'MovingObserver/' not in p:paths.add(p)
good=0
for p in sorted(paths):
  try:
    x=check_output(['git','-C',repo,'rev-parse',sci+':'+p],text=True,stderr=-3).strip()
    y=check_output(['git','-C',repo,'rev-parse',base+':'+p],text=True,stderr=-3).strip()
    assert x==y,(p,x,y)
    good+=1
  except Exception as e: print('LINK EXCEPTION',p,type(e).__name__)
print('External relative exact Git path pins',good,'/',len(paths))
