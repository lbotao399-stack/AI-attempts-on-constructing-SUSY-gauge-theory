#!/usr/bin/env python3
"""Exact checks: SU(2) imaginary Wilson boosts, genuine spin traces and
a separately labeled finite algebra model of two cuts with terminal projection.
No finite discrete model is used in the analytical site-MGF estimate."""
import itertools as it
import sympy as s
F=s.Rational;I=s.I
sx=s.Matrix([[0,1],[1,0]]); sy=s.Matrix([[0,-I],[I,0]]); sz=s.diag(1,-1)
S=(sx,sy,sz);eye=s.eye(2)
def eq(A,B):return s.simplify(A-B)==s.zeros(A.rows)
def mat(q):return q[0]*eye-I*sum((a*z for a,z in zip(q[1:],S)),s.zeros(2))
def dir(ns):return sum((a*z for a,z in zip(ns,S)),s.zeros(2))
Q=[(1,0,0,0),(F(1,2),)*4,(F(3,5),F(4,5),0,0),(F(3,5),0,F(-4,5),0),(F(3,5),0,0,F(4,5))]
dirs=[(1,0,0),(0,1,0),(0,0,1),(F(3,5),0,F(4,5))]
def cs(z):return ((z+1/z)/2,(z-1/z)/2)
N1=N2=N3=N4=N5=NG=0
for q,n,z in it.product(Q,dirs,[F(11,10),F(3,2),F(2),F(5,8)]):
    c,d=cs(z);R=c*eye+d*dir(n);g=mat(q);assert R.det()==g.det()==1
    for O in [g,g.inv()]:
        t=s.trace(O)/2;lhs=s.re(s.trace(R*O))/2
        assert lhs==c*t and lhs-t<=c-1;N1+=1
# Actual noncommuting oriented plaquette matrices, with independent imaginary
# velocities. Differentiate all four factors (including inverse at reverse hop).
for n in range(28):
    U=[mat(Q[(n+2*k)%len(Q)]) for k in range(4)]
    H=[F((n+2*k)%7-3,5)*dir(dirs[(n+k)%4])/2 for k in range(4)]
    ori=[1,1,-1,-1]
    A=[U[k] if ori[k]>0 else U[k].inv() for k in range(4)]
    B=[H[k]*U[k] if ori[k]>0 else -U[k].inv()*H[k] for k in range(4)]
    D=[H[k]**2*U[k] if ori[k]>0 else U[k].inv()*H[k]**2 for k in range(4)]
    prod=lambda m:s.prod(m,start=eye)
    deriv=sum((prod([B[i] if i==k else A[i] for i in range(4)]) for k in range(4)),s.zeros(2))
    second=sum((prod([D[i] if i==k else A[i] for i in range(4)]) for k in range(4)),s.zeros(2))
    second+=2*sum((prod([B[i] if i in (j,k) else A[i] for i in range(4)]) for j,k in it.combinations(range(4),2)),s.zeros(2))
    a=sum(F((n+2*k)%7-3,5)**2 for k in range(4))
    assert s.simplify(s.re(s.trace(deriv)))==0
    assert s.simplify(s.im(s.trace(second)))==0 and abs(s.simplify(s.trace(second)/2))<=a
    N2+=2
# Unit-direction +/- coordinate axes give exact spin average in dimensions
# 2 and 3 (only these two reps asserted). For spin-one use conjugation on
# traceless matrices, including non-real group elements of SL(2,C).
def adj(g):
    return s.Matrix(3,3,lambda i,j:s.simplify(s.trace(S[i]*g*S[j]*g.inv())/2))
for z in [F(11,10),F(3,2),F(2),F(5,8)]:
    c,d=cs(z);Ms=[];Ns=[]
    for n,sg in it.product(dirs[:3],[-1,1]):
        R=c*eye+sg*d*dir(n);Ms.append(R);Ns.append(adj(R))
    g2=s.simplify(sum(Ms,s.zeros(2))/6);g3=s.simplify(sum(Ns,s.zeros(3))/6)
    assert eq(g2,c*eye) and eq(g3,(z**2+1+z**(-2))/3*s.eye(3))
    joint=sum((s.kronecker_product(a,b) for a,b in it.product(Ms,Ns)),s.zeros(6))/36
    assert eq(joint,s.kronecker_product(g2,g3)); N3+=3
# Matrix fixture: commuting R,k on full gauge-label space, noncommuting R
# and joint Gauss P. C is a noncommuting Fock-valued density covariant under
# joint Z2. Verify both the exact two-cut sewing and direct path sum, and show
# that inserting a projection on the single changed middle site is wrong.
Z=s.Matrix([[0,1],[1,0]]);Gg=s.Matrix([[0,1,0],[1,0,0],[0,0,1]])
P=(s.eye(6)+s.kronecker_product(Gg,Z))/2
J0=s.Matrix([[2,1],[0,1]]);Jg=[J0,Z*J0*Z,s.Matrix([[3,1],[1,3]])]
J=s.diag(*Jg);C=J*J.T;Cs=[x*x.T for x in Jg]
k0=s.eye(3)+s.ones(3)/5;k=s.kronecker_product(k0,eye);K0=k0**2
X=k*C*k;T=J.T*k**2*J
assert eq(X*P,P*X) and eq(T*P,P*T)
for v in [s.Matrix([1,-2,1]),s.Matrix([2,-3,1]),s.Matrix([2,1,-3])]:
    R0=s.eye(3)+v*v.T/8;R=s.kronecker_product(R0,eye)
    assert eq(k*R,R*k) and not eq(P*R,R*P)
    for n in (4,5):
        num=s.trace(P*X**(n-1)*R*X*R); den=s.trace(P*X**n)
        false=s.trace(P*X**(n-1)*R*P*X*P*R)
        assert num>0 and num!=false; NG+=1
        cuts=[K0]*n;cuts[1]=cuts[2]=K0*R0
        D=s.Integer(0);U=s.Integer(0)
        for g in it.product(range(3),repeat=n):
            Fk=s.prod((Cs[h] for h in g),start=eye)
            for h in (0,1):
                end=g[0] if h==0 else (1-g[0] if g[0]<2 else 2)
                nxt=(*g[1:],end); f=s.trace(Z**h*Fk)/2
                D+=f*s.prod(K0[g[i],nxt[i]] for i in range(n))
                U+=f*s.prod(cuts[i][g[i],nxt[i]] for i in range(n))
        assert U==num and D==den;N4+=2
for j2 in range(1,61):
    j=F(j2,2); mags=[-j+i for i in range(j2+1)]
    assert 8*sum(1 for m in mags if m>=j/2)>=len(mags);N5+=1
for x in range(1,26):
    assert s.factorial(2*x)<=(2*x)**(2*x);N5+=1
print(f"PASS: {N1} genuine SU(2) imaginary electric half-trace modulus identities; {N2} oriented four-link first/second variations; {N3} finite spin-one-half/one and product magnetic moments; {N4} two-mark/empty direct held-path traces and {NG} incorrect intermediate Gauss controls; {N5} spin fraction and derivative budget checks.")
