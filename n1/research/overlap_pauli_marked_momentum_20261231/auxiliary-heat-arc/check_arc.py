#!/usr/bin/env python3
"""Exact SU2, direction, color product and Wilson one-link slope checks."""
import sympy as S
I=S.I
s1=S.Matrix([[0,1],[1,0]])
s2=S.Matrix([[0,-I],[I,0]])
s3=S.diag(1,-1)
sig=[s1,s2,s3]
E=S.eye(2)
c,s=S.symbols('c s',real=True)
t=S.symbols('t',real=True)
# Real cos/sin circle quotient. Exact polynomial reduction, not numeric.
circle=s**2+c**2-1
red=lambda x:S.rem(S.expand(x),circle,s)
def remat(A):return A.applyfunc(red)
def ad(X):
    return S.Matrix(3,3,lambda i,j:S.simplify(S.trace(sig[i]*(X*sig[j]-sig[j]*X))/2))
def adj(g):
    return S.Matrix(3,3,lambda i,j:S.simplify(S.trace(sig[i]*g*sig[j]*g.conjugate().T)/2))
gs=[S.eye(2)]+[I*x for x in sig]
directions=[
 S.Matrix([[0,0,0],[0,0,2],[0,-2,0]]),
 S.Matrix([[0,0,-2],[0,0,0],[2,0,0]]),
 S.Matrix([[0,2,0],[-2,0,0],[0,0,0]])]
gamma=[
 S.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
 S.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
 S.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
 S.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
g5=S.diag(1,1,-1,-1)
counts={'SU2 circle':0,'Pauli direction and Gram':0,'left color derivatives':0,'actual local Wilson slopes':0}
mut={}
for a,T in enumerate(sig):
    g=c*E+I*s*T
    assert remat(g.conjugate().T*g-E)==S.zeros(2)
    assert red(g.det()-1)==0
    counts['SU2 circle']+=2
    D=ad(I*T)
    assert D==directions[a]
    assert D.conjugate().T*D==S.diag(*[0 if i==a else 4 for i in range(3)])
    counts['Pauli direction and Gram']+=2
    assert D/2!=D
    mut['half-angle generator']=True
    assert -D!=D
    mut['opposite generator sign']=True
    for base in gs:
        # derivative at identity by a first-order real formal coordinate:
        gseries=(E+I*t*T)*base
        color=adj(gseries)
        C=adj(base)
        dC=color.diff(t).subs(t,0)
        assert dC==D*C
        counts['left color derivatives']+=1
        if dC!=C*D:mut['right instead of left group multiplication']=True
        for mu,G in enumerate(gamma):
            for seam in [-1,1]:
                # Actual H0 changes only the forward and backward block between
                # the two linked sites. Actual Gamma matrices above.
                F=seam*S.kronecker_product(S.eye(4),color)
                Fd=seam*S.kronecker_product(S.eye(4),dC)
                z=S.zeros(12)
                hop=S.BlockMatrix([[z,F],[z,z]]).as_explicit()
                slope=S.BlockMatrix([[z,Fd],[z,z]]).as_explicit()
                U5=S.kronecker_product(S.eye(2),g5,S.eye(3))
                U=S.kronecker_product(S.eye(2),G,S.eye(3))
                # Direct derivative of forward/backward Wilson stencil.
                H=U5*(-(hop+hop.conjugate().T)+U*(hop-hop.conjugate().T))/2
                Hdot=H.diff(t).subs(t,0)
                exact=U5*(-(slope+slope.conjugate().T)+U*(slope-slope.conjugate().T))/2
                assert Hdot==exact
                counts['actual local Wilson slopes']+=1
                if Hdot!= -exact and seam==-1:mut['drop AP seam sign']=True
                if Hdot!=U5*(-slope+U*slope)/2:mut['drop backward marked hop']=True
                if Hdot!=U5*(-(slope+slope.conjugate().T)-U*(slope-slope.conjugate().T))/2:
                    mut['wrong Wilson gamma derivative sign']=True
assert len(mut)==6 and all(mut.values()),mut
print('exact checks',counts)
for k in sorted(mut):print('KILLED',k)
print('PASS')
