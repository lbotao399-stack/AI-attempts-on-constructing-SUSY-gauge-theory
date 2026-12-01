# C14: finite-volume average-sign bound by mass reflection

**Result.** In the original finite compact Wilson–Majorana thermal regulator, with the same bare gauge action at the two masses, set $\delta=-m\in[0,1/2592]$ and $V=V_sN_t$. Then
$$
 \frac{Z(-\delta)}{Z_{\mathrm{abs}}(-\delta)}
 \ \ge\ \left(\frac{1-\delta}{1+\delta}\right)^{6V}.
$$
For $3^4=81$ sites at the edge of the allowed mass window this proves average sign $>0.68728$, negative probability below $0.15636$ under the actual absolute-Pfaffian law, and $Z_{\mathrm{abs}}/Z<1.45500$. This is an all-configurations finite-volume inequality, not an estimate from positive balls or IID draws. The bound is not uniform if $\delta V$ grows without bound.

## Exact pointwise reflection

Use the original Wilson stencil and thermal signs, as in [W2 at 72cd7b4a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md). At a fixed, arbitrary compact link field, write $D_m=D_0+mI$, $\operatorname{Re}D_0=K\succeq0$; no commutation of $D_0$ and $D_0^*$ is assumed. Exact mass reflection gives
$$
 (D_{+\delta})^*D_{+\delta}-(D_{-\delta})^*D_{-\delta}
   =2\delta(D_0+D_0^*)=4\delta K\succeq0.
$$
Each ordered eigenvalue of the positive Gram matrix at $+\delta$ dominates the corresponding eigenvalue at $-\delta$ by min–max. Their determinant products are ordered, including if the negative-mass Gram is singular. With the inherited unitary charge convention, $|\operatorname{Pf}(CD_m)|=\det(D_m^*D_m)^{1/4}$. For $\delta>0$ the positive-mass Wilson matrix is invertible by accretivity and the real oriented Pfaffian is on its positive branch by continuation from large positive mass. Therefore
$$
 |P(-\delta,U)|\le P(+\delta,U)
 \qquad\Longrightarrow\qquad
 Z_{\mathrm{abs}}(-\delta)\le Z(+\delta).
$$
The integration uses the **same** original nonnegative bare gauge weight on both sides. At $\delta=0$ the bound follows by continuity (including the sets of exact zero modes); no pointwise negative sign is inferred there.

## Same physical transfer comparison

The original [canonical signed-mass transfer, main 8a3955f7, equations (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L10-L94) expresses the Fock density as the same $A_{\mathrm{can}}$ congruence of $\det B_m\,\Gamma(B_m^{-1})$, with $B_m=B_0+mI$ and $1\le b_j(B_0)\le7$. Use that normalization exactly, not a fixed hopping-normalization quantity with a different mass-dependent Jacobian. For every occupation sector, the ratio between the negative- and positive-mass eigenvalues of the middle factor is the product over the unoccupied modes of $(b_j-\delta)/(b_j+\delta)$. Each factor is at least $r=(1-\delta)/(1+\delta)$ and at most 1; there are at most $6V_s$. Thus $F_{-\delta}\succeq r^{6V_s}F_{+\delta}$ before and after the unchanged congruence. The same positive gauge convolution and Wilson spatial multiplier give the corresponding physical transfer order:
$$
 K_g^{1/2}vF_{-\delta}K_g^{1/2}\succeq r^{6V_s}K_g^{1/2}vF_{+\delta}K_g^{1/2}.
$$
Here $K_g$ is the gauge convolution, distinct from the Wilson Hermitian part $K$. Restrict to the same Gauss-law invariant sector, apply min–max, then take $N_t$-th powers of the ordered **eigenvalues** and trace. This proves $Z(-\delta)\ge r^{6V}Z(+\delta)$ without assuming that integer powers preserve operator order. Combining the two comparisons proves the result.

## Consequence for certificates made from partial regions

For disjoint regions whose sign is certified, let $L_+$ be a lower bound on their positive weighted Pfaffian mass, $U_-$ an upper bound on their negative mass, and $U_?$ an upper bound on the unclassified absolute mass. Then the average sign is bounded below by $(L_+-U_--U_?)/(L_++U_-+U_?)$ whenever this denominator is positive. The bound counts the entire unclassified mass against the sign. A positive-ball lower bound alone cannot prove the needed $L_+>U_-+U_?$; it was not used in the mass-reflection proof. The reflected-mass and trace bounds give a separate finite-volume certificate even when the sign at most individual fields remains unknown. Conversely they do not give any quantitative coverage to classify those points.

The corresponding exact negative probability bound is $\mu_{\rm abs}(P<0)\le(1-r^{6V})/2$. The finite result would be uniform along any separately verified trajectory with $\delta V$ bounded, but does not give the required generic cutoff-scale bound if $\delta V$ increases. It says nothing about absolute saturated-source coefficients or fixed-link conditional normalization.

## Exact controls

~~~python
from fractions import Fraction as F
from itertools import product

# Noncommuting positive Wilson part and skew part: reflection identity
# checked exactly in a toy 2x2 matrix, not an actual Wilson background.
def gram(M):
    return [[sum(M[k][i]*M[k][j] for k in range(2))
             for j in range(2)] for i in range(2)]
def det(M):
    return M[0][0]*M[1][1]-M[0][1]*M[1][0]
delta=F(1,4)
K=[[F(1),F(1,3)],[F(1,3),F(2)]]
A=[[F(0),F(2,5)],[F(-2,5),F(0)]]
Qm,Qp=[gram([[K[i][j]+A[i][j]+d*(i==j) for j in range(2)]
            for i in range(2)]) for d in (-delta,delta)]
assert [[Qp[i][j]-Qm[i][j] for j in range(2)] for i in range(2)] == K
assert det(K)>0 and 0<det(Qm)<det(Qp)
rs=tuple((b-delta)/(b+delta) for b in (F(1),F(3,2),F(2),F(7)))
r=(1-delta)/(1+delta)
for bits in product((0,1),repeat=len(rs)):
    val=F(1)
    for x,b in zip(rs,bits):
        if b: val*=x
    assert r**len(rs)<=val<=1
b=F(2591,2593)**486
assert b>F(68728,10**5) and (1-b)/2<F(15636,10**5) and 1/b<F(145500,10**5)
print("reflection identity, 16 occupation subsets, exact 3^4 sign inequalities: pass")
~~~
