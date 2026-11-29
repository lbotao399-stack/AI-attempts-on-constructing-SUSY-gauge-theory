# Signed-cap B08: mass derivative and distant Wilson involution

Pins: SUSY #166 5e49efec6, n1/research/cliff40_20261126/15/
b08_weighted_current_20261129/ward/complete_defect_cancellation.md equations
(12)–(15); original stage30_20261124/wilson/ward/current_and_ward.md; physical
cap as pinned by the weighted packet. All sources are original full-current,
not a single electric term, and the discrete derivative has the original
central time placement.

Let Ω_C=(1/2)ψ^T Cψ summed over the original fine lattice. In Wilson mass
D_W(m)=D_W(0)+mI, the original measure derivative inserts −Ω_C. For every
original current/probe product O with no explicit m, define its raw integral
U_O and common Z. Then
   d(U_O/Z)/dm = −[U_(O Ω_C) Z−U_O U_Ω_C]/Z².
This is a finite exact Berezin coefficient identity; it never divides by a
single-background Pfaffian. If a proposed insertion explicitly depends on
m, add U_(∂_m O)/Z. Do not drop that term via a transfer representation.

The full W numerator and D denominator from #166 are quadratic in raw
readouts. Explicitly set W_raw=U_τ1 U_∂c1−U_τ2 U_∂c2 and
D_raw=U_c1 U_τ2−U_c2 U_τ1. The common Z² cancels before differentiating.
Equivalently on two independent copies of the *same* unnormalized law,
use M=Ω_C(1)+Ω_C(2) and the composite marked polynomials
X=τ1(1)∂c1(2)−τ2(1)∂c2(2),
Y=c1(1)τ2(2)−c2(1)τ1(2).
Writing raw pair integrals as brackets, the exact signed derivative is
   (W_raw/D_raw)' = (−[XM][Y]+[X][YM])/[Y]².
This is a precise same-law evaluation target, not a bound: determining the
sign requires an actual signed mixed mass insertion. Cauchy norms of
individually normalized electric rows cannot replace it.

A natural exact sign shortcut would be evenness/oddness in m near zero.
The regulator has a different involution only. On a torus of even lengths
let E(x)=(-1)^sum xμ in the chosen cover. E is periodic and respects the
antiperiodic spin seam. It anticommutes with the entire nearest-neighbor
Wilson hopping part H, including every compact gauge link. Thus
   E D_W(m) E = −D_W(−8−m).
Under the Majorana change λ→iEλ, the bilinear action is transformed exactly
and each local 12-variable Grassmann determinant is (iE)^12=1. Pure gauge
weight is unchanged. Every current linear in λ picks iE, so with a fixed
origin each two-spinor marked coefficient at separation t,x acquires
−(−1)^(t+sum x_i). In spatial Fourier variables this exchanges p and
p+π⃗, not zero momentum with itself. At any fixed p and t a centered
time derivative flips the additional time parity because t±1 have the
opposite parity. Consequently W_raw is even and D_raw is odd under
(m,p)→(−8−m,p+π⃗), provided the same full source words are used on both
sides. The ratio is odd only under that combined distant involution.
Neither original signed endpoint ±1/2592 maps to the other, and the
involution maps the zero-momentum channel outside itself. It supplies no
endpoint sign, tuning, p=0 denominator, uniform bound, or acceptance.

Replay packet/verify.py checks the signed nearest-neighbor involution including AP
seam and the two-replica quotient rule over exact rational surrogate source
polynomials. It is not a physical integration or parameter scan.
