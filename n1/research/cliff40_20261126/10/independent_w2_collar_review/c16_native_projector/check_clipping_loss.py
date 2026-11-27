from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy
x=runpy.run_path(str(Path(__file__).with_name("check_weak_sign_selection.py")))
d=x["d"]; atoms=x["samples"]; means=x["means"]
for c in range(2):
 cut=Q(1,100)
 clip=lambda x:min(cut,max(-cut,x))
 u=means[c]
 v=sum(p*clip(y[c]) for p,y in atoms)
 tail=sum(p*max(Q(0),abs(y[c])-cut) for p,y in atoms)
 mom=sum(p*y[c]**2 for p,y in atoms)
 assert abs(u-v)<=tail<=mom/(4*cut)
 assert u!=v
 print("channel",c,"clipped loss and projection loss",float(abs(u-v)),float(abs(u-v)/(2*d*d)))
# An exact nonzero joint covariance can help or hurt the linearized ratio.
# Y=(A,K), gradients grad f=(K/d^3, -1/(2d^2)).
u=Q(1);d=Q(1,2)
gd,gk=u/d**3,-1/(2*d*d)
indep=gd*gd+gk*gk
for cov,expected in ((Q(1,2),Q(52)),(Q(-1,2),Q(84))):
 assert indep+2*gd*gk*cov==expected
print("joint delta variance sign controls 52 vs 84 around independent baseline 68")
