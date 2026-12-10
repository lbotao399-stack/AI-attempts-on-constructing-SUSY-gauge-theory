#!/usr/bin/env python3
"""Independent R114 review, exact small Fock/Gaussian and finite cyclic checks; not a lattice sampler."""
import sympy as s
from itertools import product


I=s.I
def xp(m): return m.applyfunc(s.expand)
def tr(m): return s.trace(m).expand()
def comm(a,b): return a*b-b*a
def dag(m):return m.conjugate().T
def checkeq(x,y):
    if isinstance(x,s.MatrixBase):
        assert (x-y).applyfunc(s.simplify)==s.zeros(*x.shape)
    else: assert s.simplify(x-y)==0,(x,y)

# Two canonical modes, fixed order; even parity projection, NOT a gauge theory computation.
c1=s.Matrix([[0,1],[0,0]])
z=s.diag(1,-1); eye=s.eye(2); kron=s.kronecker_product
c=[kron(c1,eye),kron(z,c1)]
def dG(H):
    return sum((H[i,j]*dag(c[i])*c[j] for i,j in product(range(2),repeat=2)),s.zeros(4))
def ext(M): # sectors for ordered basis (empty,occupied second,occupied first,double).
    return s.diag(1,s.Matrix([[M[1,1],M[1,0]],[M[0,1],M[0,0]]]),M.det())
def on_even(F): return F.extract([0,3],[0,3])
P=c[0]*c[1]
D=on_even(P)
assert D!=s.zeros(2) and D**2==s.zeros(2)
v=s.symbols('v',real=True)
hops=0
for H in [s.eye(2),s.Matrix([[0,I],[-I,2]]),s.Matrix([[2,1+I],[1-I,-3]])]:
    E=ext(s.eye(2)+v*H)
    checkeq(E.diff(v).subs(v,0),dG(H))
    checkeq(E.diff(v,2).subs(v,0),dG(H)**2-dG(H**2))
    hops+=1

cases=ordered=wrap=rel=mixed_cuts=0
for a,b,c0 in [(1,2,3),(2,1,1),(3,2,2)]:
    # Mock two-valued link var, true CAR and full Gaussian exterior factor;
    # the physical even-parity block is invariant under all even operators used.
    E0=(s.eye(4)+(1+I*a)*P)*ext(s.Matrix([[a+1,1],[1,2]]))
    E1=(s.eye(4)+(b-I)*P)*ext(s.Matrix([[1,0],[0,c0]]))
    J=s.diag(on_even(E0),on_even(E1))
    K=kron(s.Matrix([[2,1],[1,3]]),s.eye(2))
    C=xp(J*dag(J)); X=xp(K*C*K); Y=xp(dag(J)*K); T=xp(Y*dag(Y))
    Xpow=[s.eye(X.rows)]
    for n0 in range(8): Xpow.append(xp(Xpow[-1]*X))
    T4=xp(xp(T*T)**2)
    checkeq(X,dag(Y)*Y)
    A=kron(eye,D); Ah=dag(A)
    G=A+Ah; F=I*(A-Ah)
    for f in [F,G,2*G-F]:
        B=xp(J.inv()*f*J)
        h=xp((B+dag(B))/2); k=xp((B-dag(B))/2)
        R=xp(4*k*k+2*comm(h,k))
        checkeq(K*comm(f,comm(f,C))*K,dag(Y)*R*Y)
        checkeq(tr(Xpow[3]*xp(comm(f,comm(f,X)))),tr(T4*R))
        assert tr(T4*xp(k*k)).is_nonpositive
        rel+=1
    # Both perturbed factors act at this one cut, not on two independently sampled fields.
    sg=s.symbols("sg",real=True); tt=s.symbols("tt",real=True)
    K0=s.Matrix([[2,1],[1,3]]); R0=K0+2*s.eye(2)
    Hg=s.Matrix([[1,I],[-I,a]])
    g0=on_even(dG(Hg)); ff=kron(R0,s.eye(2)); gg=kron(s.eye(2),g0)
    block=kron(K0*(s.eye(2)+sg*R0)*K0,on_even(ext(s.eye(2)+tt*Hg)))
    checkeq(block.diff(sg,tt).subs({sg:0,tt:0}),K*(ff*gg)*K)
    checkeq(comm(ff,gg),s.zeros(4))
    mixed_cuts+=1
    for N in [2,4,8]:
        def Cfg(f,g,t):
            return tr(xp(Xpow[N-t]*f)*xp(Xpow[t]*g))
        S=xp(A*X+X*Ah)
        S2=A*A*X+X*Ah*Ah+2*A*X*Ah
        corr=[tr(Xpow[N-1]*S2)]+[tr(xp(Xpow[N-t-1]*S)*xp(Xpow[t-1]*S)) for t in range(1,N)]
        kcontact=tr(Xpow[N]*comm(Ah,A))
        assert kcontact!=0
        def periodic(t):
            return (Cfg(A,A,t%N)+Cfg(Ah,Ah,t%N)+Cfg(A,Ah,(t+1)%N)+Cfg(Ah,A,(t-1)%N))
        for t in range(N):
            checkeq(corr[t],periodic(t)+(kcontact if t==N-1 else 0))
            ordered+=1
        assert corr[N-1]!=periodic(N-1)
        weights=[-1] if N==2 else [-1,I,-I]
        for w in weights:
            def ft(values):
                return sum(w**t*val for t,val in enumerate(values))
            # left/right differ by reciprocal scalar phases from Hermitian H(+/-u);
            # w=e^-iu. No need to introduce sqrt(w) into rational complex arithmetic.
            f=A+w*Ah; g=A+1/w*Ah if w!= -1 else A-Ah
            test=ft([Cfg(f,g,t) for t in range(N)])
            checkeq(ft(corr),test+w**(N-1)*kcontact)
            wrap+=1
        cases+=1

pairs=0
for n,q,w,h,k in product([4,8],[s.Integer(0),s.Rational(1,7),s.Rational(3,4),s.Integer(1)],[I,-I],[1,-2],[3,-1]):
    # Directly pair in an ordered thermal eigenbasis. Both complex and real parts tested.
    coeff=h+I*k
    sign=s.im(w.conjugate()) # sin(u), w=e^-iu
    zz=2-w-w.conjugate()
    den=(1-q)**2+q*zz
    direct=sum(w**t*(coeff*q**t+coeff.conjugate()*q**(n-t)) for t in range(n))
    formula=(1-q**n)*(h*(1-q*q)/den+2*q*sign*k/den+I*k)
    checkeq(direct,formula)
    checkeq(2*q*sign/den-2*sign/zz,-2*sign*(1-q)**2/(zz*den))
    pairs+=1
print(f"PASS: {hops} literal two-mode hopping second jets; {rel} relative bridges; {mixed_cuts} simultaneous electric/hopping cut second jets; {cases} complex gauge/Fock fixtures, {ordered} ordered-clock readings, {wrap} corrected hard DFT and nonzero wrap-contact controls; {pairs} finite paired cross kernels")
