"""Exact finite checks of the paired compression and scalar averaging bound."""
from fractions import Fraction as F
from random import Random


def tr(A):return sum(A[i][i] for i in range(len(A)))
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def add(A,B):return [[x+y for x,y in zip(ra,rb)] for ra,rb in zip(A,B)]
def transpose(A):return list(map(list,zip(*A)))
def gram(A): return mul(transpose(A),A)
def polar(A,B): return tr(A)*tr(B)-tr(mul(A,B))

def quat_real(A):
    # Real 2x2 symmetric matrix tensored with I_2: quaternionic real subclass.
    return [[A[i//2][j//2]*int(i%2==j%2) for j in range(4)] for i in range(4)]

def pf4(A):return A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2]
def cover_weights(L,j):
    w={0:F(1)}
    for _ in range(j):
        new={}
        for x,a in w.items():
            for k in range(-(L//2),L//2+1): new[x+k]=new.get(x+k,F(0))+a/L
        w=new
    return w

def main():
    rng=Random(20270102)
    J=[[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]]
    for _ in range(120):
        A=gram([[rng.randrange(-5,6) for _ in range(2)] for _ in range(3)])
        B=gram([[rng.randrange(-5,6) for _ in range(2)] for _ in range(3)])
        C=gram([[rng.randrange(-5,6) for _ in range(2)] for _ in range(3)])
        D=gram([[rng.randrange(-5,6) for _ in range(2)] for _ in range(3)])
        assert polar(add(A,C),add(B,D))>=polar(A,B)>=0
        HA,HB=mul(quat_real(A),J),mul(quat_real(B),J)
        assert pf4(add(HA,HB))-pf4(HA)-pf4(HB)==polar(A,B)
    for L in (3,5,7):
        for j in (1,2,4,7):
            w=cover_weights(L,j)
            assert sum(w.values())==1
            # One dimensional partition of unity; the literal four-dimensional
            # tensor product has reverse sum L^-4 and row sum 1.
            for r in range(L):
                assert sum(c for k,c in w.items() if k%L==r)==F(1,L)
    print('PASS: 120 exact rational polarized Pfaffian/PSD comparisons; 12 exact averaging residue partitions.')

if __name__=='__main__':main()
