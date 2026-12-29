"""Exact finite regression of literal retained profile scalar identities.
Algebra only: this does not bound physical H_low or certify source transfer.
"""
from sympy import Matrix, eye, zeros, diag, Rational, kronecker_product
from itertools import product
P=Matrix([[0,1],[-1,0]])
checks=0

def eq(x,y):
    global checks
    assert x==y, (x,y)
    checks+=1

# Site/chirality ordering: (+0,+1,+2,-0,-1,-2), doubled charge pair.
# Real accretive normal GW-like valence blocks, rational site frame changes,
# and retained B with literal C-compatibility. All height projections exactly
# commute with K and J, each whole height includes both conjugate Weyl modes.
G0=diag(1,1,1,-1,-1,-1)
J=kronecker_product(G0,P)
Gret=diag(1,1,-1,-1); Js=kronecker_product(Gret,P)
N=12; R=8

def rot(n,i,j,t):
    M=eye(n); c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    M[i,i]=M[j,j]=c;M[i,j]=-s;M[j,i]=s
    return M

for seed in range(1,9):
    A=zeros(6); Es=[]
    for k in range(3):
        a=Rational(seed+k+1,seed+3); b=Rational((-1)**k*(k+1),seed+1)
        if seed%4==0 and k==0: a=Rational(13+seed);b=0 # pure zero-height-like, large real
        if seed%4==1 and k==2: a=0;b=0 # unit mode
        A[k,k]=A[k+3,k+3]=a;A[k,k+3]=b;A[k+3,k]=-b
        E=zeros(6);E[k,k]=E[k+3,k+3]=1;Es.append(E)
    Q=rot(6,0,1,Rational(1,seed+2))*rot(6,1,2,Rational(seed,seed+3))*rot(6,3,4,Rational(2,seed+4))*rot(6,4,5,Rational(1,seed+1))
    K=kronecker_product(Q*A*Q.T,eye(2)); Elist=[kronecker_product(Q*e*Q.T,eye(2)) for e in Es]
    B0=Matrix([[1,0,Rational(1,2),0,0,0],[0,Rational(1,2),Rational(1,3),0,0,0],[0,0,0,Rational(1,2),1,0],[0,0,0,0,Rational(1,2),Rational(1,3)]])
    B=kronecker_product(B0/(seed+1),eye(2)); H=B*K*B.T; Qp=(eye(R)+H).inv(); KA=K-K*B.T*Qp*B*K
    eq(J*B.T,B.T*Js); eq((K*J).T,-K*J);eq((KA*J).T,-KA*J)
    eq(sum(Elist,zeros(N)),eye(N)); Hs=[B*E*K*B.T for E in Elist];eq(sum(Hs,zeros(R)),H)
    for k in range(3):
        eq(Elist[k]*K,K*Elist[k]);eq(Elist[k]*J,J*Elist[k])
    for trial in range(1,5):
        f=Matrix(1,N,[Rational(((-1)**(i+trial))*(i+trial+1),seed+trial+i+1) for i in range(N)])
        r=Matrix(1,R,[Rational(((-1)**i)*(i+1),seed+trial+2) for i in range(R)]);g=r*B
        u=[f*E*KA*B.T for E in Elist];v=[B*KA*J*(g*E).T for E in Elist]
        for c,d in product(range(3),repeat=2):
            lhs=(f*Elist[c]*KA*J*(g*Elist[d]).T)[0]
            direct=(int(c==d)*u[c]*(eye(R)+H)*Js*r.T-u[c]*Hs[d]*Js*r.T)[0]
            off=sum((u[c]*(eye(R)+H)*v[e])[0] for e in range(3) if e!=c) if c==d else -(u[c]*(eye(R)+H)*v[d])[0]
            eq(lhs,direct);eq(lhs,off+(u[c]*Js*r.T)[0]*int(c==d))
            if c!=d: eq(Hs[d]*Js*r.T,(eye(R)+H)*v[d])
    # General algebraic partition into one height (incl. zero-height-like case) and rest.
    for k in range(3):
        h=Hs[k];S=eye(R)+H-h
        eq(h-h*Qp*h,S-S*Qp*S)
        eq(h*Qp,eye(R)-S*Qp);eq(Qp*h,eye(R)-Qp*S)
print(f'{checks} exact rational independent-height profile, retained charge, and block cancellation checks passed.')

# Independent exact nonorthogonal, approximate oblique-height residual identities.
# The sign in the low/high expansion matters before absolute sums.
start=checks
for s in range(1,13):
    B=Matrix([[1,Rational(1,s+1)],[Rational(1,s+2),1]])
    K1=diag(Rational(s+5),0);K2=diag(0,Rational(s+7));h1=B*K1*B.T;h2=B*K2*B.T;HL=h1+h2
    HH=Matrix([[Rational(s+1,3),Rational(1,2)],[-Rational(1,2),Rational(s+2,4)]])
    S=eye(2)+HH;Q=(S+HL).inv()
    Ps=[B*diag(1,0)*B.inv(),B*diag(0,1)*B.inv()]
    hs=[h1,h2]
    for c,d in product(range(2),repeat=2):
        eq(hs[c],Ps[c]*HL);eq(hs[d],HL*Ps[d].T)
        eq(int(c==d)*hs[c]-hs[c]*Q*hs[d],Ps[c]*(S-S*Q*S)*Ps[d].T)
    # Deliberately perturb the output test matrices: these need not be projectors.
    As=[p+Matrix([[0,Rational(1,s+3)],[Rational(1,s+5),0]]) for p in Ps]
    for c,d in product(range(2),repeat=2):
        A=hs[c]-As[c]*HL;Br=hs[d]-HL*As[d].T;Z=int(c==d)*hs[c]-As[c]*HL*As[d].T
        eq(int(c==d)*hs[c]-hs[c]*Q*hs[d],As[c]*(S-S*Q*S)*As[d].T+Z-A*(eye(2)-Q*S)*As[d].T-As[c]*(eye(2)-S*Q)*Br-A*Q*Br)
        # Correct negative signs of the external low/high coefficient.
        eq(-hs[c]*Q*HH,-As[c]*(eye(2)-S*Q)*HH-A*Q*HH)
        eq(-HH*Q*hs[d],-HH*(eye(2)-Q*S)*As[d].T-HH*Q*Br)
    # Remove a dominant height: arbitrary nonnormal accretive H0 with other blocks.
    H0=Matrix([[s+10,Rational(2,s+1)],[-Rational(2,s+1),s+11]])
    Sd=eye(2)+HH+h1+h2;Qd=(Sd+H0).inv()
    eq(H0-H0*Qd*H0,Sd-Sd*Qd*Sd)
    for other in (HH,h1,h2):
        eq(-H0*Qd*other,-(eye(2)-Sd*Qd)*other)
        eq(-other*Qd*H0,-other*(eye(2)-Qd*Sd))
print(f'{checks-start} further exact oblique-height residual and dominant-height cancellation checks passed, including both negative low/high signs.')
