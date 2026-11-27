from fractions import Fraction as Q
import runpy,json
from pathlib import Path
S=Path(__file__).with_name("check_weak_sign_selection.py")
x=runpy.run_path(str(S)); q=x["weights"]; a=x["s"]; K=x["K"]; P=x["P"]
atoms=[]
for i in range(2):
 for j in range(2):
  atoms.append((q[i]*q[j],((a[i]+a[j])/2,K(i,j,P[0]),K(i,j,P[1]))))
mu=[sum(p*y[i] for p,y in atoms) for i in range(3)]
sig=[[sum(p*(y[i]-mu[i])*(y[j]-mu[j]) for p,y in atoms)
      for j in range(3)] for i in range(3)]
det=sum(sig[0][i]*(sig[1][(i+1)%3]*sig[2][(i+2)%3]-sig[1][(i+2)%3]*sig[2][(i+1)%3]) for i in range(3))
assert det==0 and sig[0][0]*sig[1][1]>sig[0][1]**2 # exactly rank two
assert sig[0][1] and sig[0][2] # sign normalizer and projections not independent
# exact known covariance + independent paired draws only. For chosen alpha,
# ensure projected confidence widths by comparing squared widths.
def admiss(n,rank,alpha,width):
 return all(rank*sig[i][i]<=n*alpha*(width[i]**2) for i in range(3))
w=[Q(1,128),Q(1,8192),Q(1,8192)]
assert not admiss(1,2,Q(1,10),w)
assert admiss(10**8,2,Q(1,10),w)
print("joint signed rank 2 dE,dB covariance",float(sig[0][1]),float(sig[0][2]))
print("one paired draw rejected and 10^8 illustrative known-covariance pair count passes widths; not an actual resource estimate")
