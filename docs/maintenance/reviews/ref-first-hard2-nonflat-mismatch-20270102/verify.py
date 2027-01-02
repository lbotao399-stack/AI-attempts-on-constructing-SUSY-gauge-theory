from fractions import Fraction as F
import numpy as np
# Exact matrix test for signed complete mismatch and defect decompositions.
for k in range(1,100):
    M0=np.array([[F(1),F(0)],[F(0),F(0)]],dtype=object)
    N0=np.array([[F(0),F(0)],[F(0),F(1)]],dtype=object)
    D=np.array([[F((k+3*i+j)%11-5,100) for j in range(2)] for i in range(2)],dtype=object)
    E=np.array([[F((2*k+i+5*j)%13-6,100) for j in range(2)] for i in range(2)],dtype=object)
    M=M0+D;N=N0+E
    x=np.array([F(k,10),F(0)],dtype=object);y0=M0.T@x
    a=x+np.array([F(1,50),F(-1,30)],dtype=object);y=y0+np.array([F(-1,80),F(1,100)],dtype=object)
    assert np.all(M.T@a-y==D.T@a+M0.T@(a-x)-(y-y0))
    assert np.all(N@y==E@y+N0@(y-y0))
    I=np.eye(2,dtype=object)
    assert np.all(I-M.T@M-N.T@N==-D.T@M-M0.T@D-E.T@N-N0.T@E)
# Logarithmic-scale diagnostics: unaffected delayed loss ratio.
import math
for ly in [100,200,400,800]:
    b=math.ceil(ly**2);glog=-ly/2;Slog=math.log(ly)**2;Tlog=.98*glog;tlog=glog+Slog
    assert 6*math.log(b)+2*Tlog-tlog < 0
    assert 5*math.log(b)+Tlog < 0
print("PASS: 99 exact complete mismatch/complement/defect identities; 8 delayed threshold diagnostics")
