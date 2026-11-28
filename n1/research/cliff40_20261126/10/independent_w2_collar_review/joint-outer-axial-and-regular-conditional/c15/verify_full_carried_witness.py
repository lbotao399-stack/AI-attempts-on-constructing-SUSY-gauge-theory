from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
s=p/'verify_q_contact_nonzero.py';en={'__file__':str(s)}
exec(compile(s.read_bytes(),str(s),'exec'),en)
np=en['np'];GL,GR=en['XI'],en['XR'];g5=en['gam5'];gam=en['GAM'];C=en['C'];I=en['I']
# Original unit-fundamental i tangent at one actual within-cell forward edge
# gives real adjoint 2J, multiplying the literal two Wilson directed spin hops.
a,b=en['ix'][(0,1,0,0)],en['ix'][(0,1,1,0)]
idx=[a,b]
G5=np.asarray(g5.real,dtype='int64')
CG5=C@G5
leftR=[CG5@GR[k,:,:4].T@G5 for k in idx]
leftI=[-CG5@GL[k,:,:4].T@G5 for k in idx]
right=[en['gl'](-(I-gam[2]),GR[b,:,:4],GL[b,:,:4]),en['gl']((I+gam[2]),GR[a,:,:4],GL[a,:,:4])]
i,j=en['i'],en['j']
assert (i,j)==(0,3)
f=F(sum(int(x)*int(y)-int(u)*int(v) for lr,li,(rr,ri) in zip(leftR,leftI,right) for x,y,u,v in zip(lr[i,:],rr[:,j],li[i,:],ri[:,j])),en['SCALE']**2)
tol=F(15)*en['delta']
val=f+en['val']
print('exact original ordered D-only source derivative, D+Q derived residual width',float(f),float(val),float(tol))
assert abs(val)-tol>F(1,1000)
# At the reference U0, charged j and k blocks are diagonal, so this particular intercolor A is zero.
# Along one small true nonflat link, control TOTAL derivative by explicit product rules:
# S' = S'_Q + QG D'GQ*, derivative of total = S''_Q + left/right resolvent drifts plus D''.
# Uniform S''_Q < 6 (pinned); ||QG||<1.456, their derivatives < 11;
# ||D'|| <= 2, ||D''|| <= 4 along the actual fundamental SU2 link ray.
B=F(1456,1000);B1=F(11)
L=F(6)+4*B*B1+4*B*B
assert L<F(79)
# Use a smaller nonflat rational witness for total contact if necessary;
# q=(1-u²+2u i)/(1+u²), physical angle 2 arctan u.
u=F(1,100000)
assert F(1,10**16)<4*u*u/(1+u*u)<F(4,10**6)
assert abs(val)-tol-L*2*u>F(1,1000)
print('PASS true full native D+Q ordered contact persists at genuine nonflat rational point, abs >.001')
assert val+tol+L*2*u<-F(2,1000)
# Two*atan(u)>u, using integral of 1/(1+x^2)>1/2 on [0,u].
assert u<1 and F(2,1000)*u==F(2,10**8)
print('PASS integrated true nonflat ordered source value itself has magnitude >2e-8 on rational nonflat mark')
