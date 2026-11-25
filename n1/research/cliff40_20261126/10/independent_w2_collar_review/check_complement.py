"""Exact W2 same-law averaged block complement budget (no concentration asserted)."""
from pathlib import Path
from fractions import Fraction as F

from local_curvature_radius import A, S, H, D, K, bound, correction, weight_for

TARGET = F(9,10)
DELTA = F(2668113, 10**13)
MU = F(2,10**9)
D_MARK = 8*MU+(1+MU)**8-1
C_MARK = 3*K*(MU+(1+MU)*D_MARK/(D-D_MARK))
B_MAX = K+C_MARK
PATCH_PLAQ = 6*8**2*9**2

def main():
    W,V=weight_for(float(TARGET))
    b = correction(DELTA,MU)
    qR,qL=bound(b,V,W)
    assert max(qR,qL)<=TARGET
    def cap(rows,weights,multipliers):
        return min((1-F(sum(int(a)*w for a,w in zip(row,weights)),S*wi)-b*F(h,wi))*wi/(B_MAX*h)
                   for row,wi,h in zip(rows,weights,multipliers) if h)
    p_r = cap(A,W,[int(h)*sum(W) for h in H])
    p_l = cap(A.T,V,[sum(int(h)*v for h,v in zip(H,V))]*len(V))
    p = min(p_r,p_l)
    assert max(bound(b+B_MAX*p,V,W))==1
    budget = F(2,10**5)
    qr,ql=bound(b+B_MAX*budget,V,W)
    assert max(qr,ql)<1
    print(f'B_max={float(B_MAX):.12f}; internal plaquettes={PATCH_PLAQ}')
    print(f'critical p_R={float(p_r):.12g}; p_L={float(p_l):.12g}; min={float(p):.12g}')
    print(f'test p={float(budget):.12g} gives q_R={float(qr):.12f} q_L={float(ql):.12f}')
    print(f'worst per-plaquette union sufficient p/P={float(budget/PATCH_PLAQ):.12g}')
    print(f'unweighted complement row prefactor={float(max(H)*len(V)*B_MAX):.12f}')
    print(f'unweighted complement column prefactor={float(sum(H)*B_MAX):.12f}')

if __name__=='__main__':
    main()
