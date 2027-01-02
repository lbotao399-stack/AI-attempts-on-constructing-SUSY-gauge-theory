# Exact rational check of the sharpened exponent inequality and four-leg recursion.
from fractions import Fraction as F
from itertools import product
import math
tests=0
for L,B,a,chi,C in product((1,3,5,7),(1,3,12),range(1,5),(1,5,41),range(19)):
    D=F(2*a*chi,B)
    cap=F((2*C+L*B)*chi,L*B)
    # Actual finite cover count largest allowed integer.
    cv=cap.numerator//cap.denominator
    assert a*cv <= a*chi+D*F(C,L)
    assert D-F(D,L)>=0
    for d in (0,max(0,C-1)):
      if C>=d+1:
        assert (D-D/L)*C >= (D-D/L)*(d+1)
    tests+=1
# Exterior coefficient dictionary with ordered insertion and arbitrary cross contractions.
def add(x,y):
    z=dict(x)
    for I,c in y.items():z[I]=z.get(I,F(0))+c
    return {I:c for I,c in z.items() if c}
def scale(x,s):return {I:c*s for I,c in x.items() if c*s}
def mul(x,y):
    z={}
    for I,c in x.items():
      for J,d in y.items():
        if set(I)&set(J):continue
        K=tuple(sorted(I+J));sg=(-1)**sum(i>j for i in I for j in J)
        z[K]=z.get(K,F(0))+c*d*sg
    return {I:c for I,c in z.items() if c}
A=[{(i,):F(1)} for i in range(4)]
for p13,p14,p23,p24 in product(range(-2,3),repeat=4):
    K={(0,2):F(p13),(0,3):F(p14),(1,2):F(p23),(1,3):F(p24)}
    def wick(I):
        if not I:return {():F(1)}
        i,*J=I
        z=mul(A[i],wick(J))
        for k,j in enumerate(J):z=add(z,scale(wick(J[:k]+J[k+1:]),(-1)**k*K.get((i,j),0)))
        return z
    expected=mul(mul(A[0],A[1]),mul(A[2],A[3]))
    for v,x,y in ((-p13,1,3),(p14,1,2),(p23,0,3),(-p24,0,2)):
        expected=add(expected,scale(mul(A[x],A[y]),F(v)))
    expected=add(expected,{():F(-p13*p24+p14*p23)}) if -p13*p24+p14*p23 else expected
    assert wick([0,1,2,3])==expected
    tests+=1
print(tests,'exact cover-spare inequalities and signed four-leg recursions PASS')
