# A finite list of plaquette moments pays the magnetic normalization

The source call in [the selected U18 theorem](../mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Terminal.lean#L66)
takes a real subtraction on the chosen filter. Here is an explicit
one for every geometry, bare coupling and cutoff. It uses the
**unmarked** magnetic ensemble at gauge parameter zero. The actual
mass stays zero throughout. At the actual gauge parameter it gives

$$
 1\ \le\ e^{-u}Z_P\ \le\ 2.
 \tag{1}
$$

There is no size match with a second box, no interpolation condition
on the coupling family and no estimate on a limiting measure in (1).
In particular both source calls can now be made at the same
[registry](registry.md) from the assumptions of [the programme](closure.md).
They give the same closed vacuum projection.

There are two limitations.

* This construction is for the real compensation allowed by that
  source call. It makes no analyticity, locality, additivity or
  regularity claim about the subtraction. If the particular
  vacuum-energy subtraction of the coupling family is prescribed,
  [the comparison for that subtraction](matching.md) is still required.
  The principal family estimates always use their original counterterm.
* A sure bound on the denominator cannot imply the sign of an inserted
  integral. Section 4 gives an equivalent finite-moment test for that
  remaining estimate, allowing signed integrands. No positive lower
  margin for the actual marked data is asserted here.

## 1. Keep the original law

Write $n$ for the side in lattice units. Fix the geometry, the
magnetic transition functions and the two insertions. For a link
configuration $U$ define

$$
 S(U) = \frac12 \sum_{x\in(\mathbb Z/n)^4}\sum_{\mu<\nu}
  \Re\operatorname{Tr} U_{\mu\nu}(x),\qquad M=6 n^4 .
$$

The plaquettes are computed on the magnetic lift with each base site
counted once. Each matrix belongs to $SU(2)$, so $|S|\le M$.
In [the actual U01 weight](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L65)
all coupling dependence is in the exponential.
The factorization in [ExpGauge](SectorGap/ExpGauge.lean) is simply

$$
 \rho_\beta(U)=e^{\beta S(U)}\rho_0(U).
$$

It holds also where the cutoff vanishes. In particular $\rho_0$
still contains **all collars**. With $dH$ the original product Haar
measure let

$$
 w_O(U)=\Re\left(\rho_0(U)\,\mathrm{Berezin}_{U,0}(O(U))\right),
 \qquad D(w)=\int e^{\beta S} w\,dH.
$$

Then $Z_P=D(w_1)$ and $B=D(w_O)$, where $O$ is exactly
[the ordered product of the plus insertions](../lattice_gap_dag_20261229/LatticeDag/TwistedReal.lean#L21).
The normalization $X.Z$, the two test functions, the physical lattice
spacing and the two contact terms from **A at the target coupling**
are left in $O$. Even at reference coupling zero none of them is
recomputed in P.

The integrability argument expands the finite smeared polynomial
using `Periodic.good_poly`, `Compact.good_mul` and
`Periodic.good_integrable`. It therefore remains valid on gauge
fields where inversion of an overlap matrix would be inappropriate.
[The earlier sign proof](../mass_gap_u19_physical_sector_20261230/Positive.lean)
gives $w_1\ge 0$ and $Z_P>0$. The insertion $w_O$ is allowed either sign.

## 2. A relative enclosure with a finite degree

For $r>0$, set $\lambda=|\beta|M$, $\sigma=1$ for $\beta\ge0$ and
$\sigma=-1$ otherwise, and

$$
 m=1+\left\lceil 2\lambda(1+r)/r\right\rceil,\qquad
 P_m(x)=\sum_{j=0}^{m-1}\frac{x^j}{j!}.
$$

For $x=\lambda+\beta S\in[0,2\lambda]$, positivity of all terms and
the first moment identity give

$$
 m(e^x-P_m(x))\le \sum_{j\ge m}j\,\frac{x^j}{j!}
 \le x e^x .
$$

Hence $P_m(x)\le e^x\le(1+r)P_m(x)$. This includes $x=0$ and
$\beta=0$. [ExpCut](SectorGap/ExpCut.lean) proves this estimate.
Writing

$$
 L_j(w,\sigma)=\int(M+\sigma S)^j w\,dH,\quad
 Q_r(w)=e^{-\lambda}\sum_{j=0}^{m-1}\frac{|\beta|^j}{j!}\, L_j(w,\sigma)
$$

gives $Q_r(w)\le D(w)\le(1+r)Q_r(w)$ for nonnegative $w$.
[ExpList](SectorGap/ExpList.lean) proves the finite-sum formula
from the integrated polynomial. The degree at $r=1$ is at most
$\lceil24|\beta|n^4\rceil$. For a fixed geometry and fixed sign the
list for $w_1$ is independent of the magnitude of the bare coupling.
No target-coupling partition integral occurs in the definition of this list.

## 3. Use the bound in the source theorem

Take $u=\log Q_1(w_1)$. Positivity follows from
$0<Z_P\le 2Q_1(w_1)$. Dividing the two inequalities of §2 by
$Q_1(w_1)$ proves (1). The two cofinal maps of the
[calibrated response](matching.md) give, eventually,

$$
 B \ge (\delta/2)\,u_f u_g\, Z_P,
 \qquad B/Z_P\longrightarrow t\,u_f u_g,
$$

where $u_f,u_g>0$ are the physical profile masses and $t$ is the
square of the measured scalar. It follows that
$e^{-u}B\ge(\delta/2)u_f u_g>0$ on that tail. The upper vacuum
constant is exactly $2$.

[RegistryScalar](SectorGap/RegistryScalar.lean) uses this particular
subtraction in `PairPath.moments`. The choice is common to all sectors.
`ProfileTest.paid` then supplies `RegisteredScalar` and
`at_registry` keeps the actual result of the compensated call, including
the threshold $d$, on the identical registry. In particular
`AtRegistry` has an existential conclusion for $d$ with no price
hypothesis in front of it. Equality of the cuts follows from the two
physical vacuum projections. The proof does not equate the two
numerical thresholds.

## 4. Test a signed pair without a target-coupling P integral

For the marked data use the lower estimate

$$
 H_r(w)=Q_r(w)-rQ_r(|w|).
$$

The pointwise weight difference lies between zero and $r$ times
the polynomial weight. Thus

$$
 |D(w)-Q_r(w)|\le r Q_r(|w|),\qquad
 D(w)-2rD(|w|)\le H_r(w)\le D(w).
$$

All terms use real integrable densities. The absolute moment is formed
**after** taking the real part, and **before** integrating. In
[ExpMoment](SectorGap/ExpMoment.lean) these inequalities yield two
finite implications.

| Assumption | Conclusion |
|---|---|
| $B\ge c Z_P$ with $c>0$ | Some $0<r\le1$ gives $H_r(w_O)\ge(c/2)Q_r(w_1)$ |
| $H_r(w_O)\ge bQ_r(w_1)$ with $b>0$ and $0<r\le1$ | $B\ge(b/2)Z_P$ |

For the first implication, it suffices to take the minimum of one and
$c Z_P/(4(D(|w_O|)+1))$. This is an existence proof. To verify the
test one is free to try successively smaller $r$. Every success uses
only finite lists. There is no estimate here on the number of terms
needed in a cancellation problem.

Apply these implications inside [the finite set of periods](matching.md).
The strictly positive margin precedes the period subsequence. Within
the cover the witness $r$ may depend on the box. This gives
`MomentTest.iff_covered` in [MomentTest](SectorGap/MomentTest.lean).
The implication in each direction loses at most a factor two on the
margin. The existence conditions are equivalent. In particular a fixed
lower bound on $B/Z_P$ at **every** sufficiently large box is unnecessary.

## 5. A signed check

At two action values $-1,1$ set $M=\beta=1$. After removing the
common $e^{-1}$ factor, the exact kernel is $(1,e^2)$ and the
$r=1$ polynomial kernel is $(1,7)$. With signed weights
$(36/5,-1)$ the polynomial gives $1/5$ and the true value is negative.
The corrected lower estimate rejects the false positive.

[check_moments.py](check_moments.py) also checks the opposite
cancellation $(-7,1)$ with vacuum weights $(3,1)$. The coarse signed
reading is zero. At $r=1/64$ the lower estimate certifies more than
one hundredth of the vacuum reading. All comparisons use rational
arithmetic and a separate geometric remainder. These examples test
the error accounting. They make no claim about the size or sign of
the actual inserted integral.
