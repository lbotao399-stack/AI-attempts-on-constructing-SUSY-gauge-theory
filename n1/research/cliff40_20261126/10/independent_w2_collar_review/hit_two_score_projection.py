"""Exact SU(2) quaternion witness for the same-bond ordered log contact."""
from fractions import Fraction as F
def mul(M,N):
    p,a,b,c=M; q,x,y,z=N
    return (p*q-a*x-b*y-c*z,
            p*x+a*q+b*z-c*y,p*y-a*z+b*q+c*x,p*z+a*y-b*x+c*q)
def sc(M,N): return mul(M,N)[0]
def sub(M,N): return tuple(a-b for a,b in zip(M,N))
A=(0,1,0,0); B=(0,0,1,0)
Hp=(F(3,5),0,0,F(4,5)); Hm=(F(3,5),0,0,-F(4,5))
assert mul(A,A)==mul(B,B)==(-1,0,0,0)
D=mul(B,A); E=mul(A,B)
C=tuple(F(x,2) for x in sub(D,E))
assert D==C and C==(0,0,0,-1)
assert tuple([Hp[0],sc(A,Hp),sc(B,Hp)])==tuple([Hm[0],sc(A,Hm),sc(B,Hm)])==(F(3,5),0,0)
assert (sc(D,Hp),sc(E,Hp),sc(D,Hm),sc(E,Hm))==(F(4,5),-F(4,5),-F(4,5),F(4,5))
# Nonorthogonal same-bond marks: BA=−d I+C, exact symmetric and antisymmetric pieces.
B2=(0,F(3,5),F(4,5),0)
D2=mul(B2,A); E2=mul(A,B2)
assert tuple((x+y)/2 for x,y in zip(D2,E2))==(-F(3,5),0,0,0)
assert tuple((x-y)/2 for x,y in zip(D2,E2))==(0,0,0,-F(4,5))
assert (sc(D2,Hp),sc(E2,Hp))==(F(7,25),-1)
# Parallel directions share both projection channels; no perpendicular part.
B3=(0,-2,0,0)
assert mul(B3,A)==mul(A,B3)==(2,0,0,0)
print("orthogonal marks P0,PA,PB same; ordered contacts +/-4/5 reverse sign")
print("nonorthogonal ordered contacts 7/25 and -1 retain scalar + perpendicular terms")
print("parallel marks commute: no perpendicular channel")
