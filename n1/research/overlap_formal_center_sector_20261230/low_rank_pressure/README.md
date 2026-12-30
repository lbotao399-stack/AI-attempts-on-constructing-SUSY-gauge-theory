# Low-rank pressure for the clipped adjoint Majorana integral

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· D11 standalone supplier to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· 29 December 2026 UTC · human operator Renko6626 · OpenAI Codex.
See the [verification and review receipt](receipt.md) and [source pins](pins.json).

**Result.** At fixed physical side, all 64 fluxes satisfy the following
bound in their own minimal-coefficient units, on the analytic inputs
specified below. For fixed $A>0$, put
$$
 x=Aa\rho^2,\quad T_j=xj^{-5/2},\quad
 M=V\beta^{-3-1/100000},\qquad J=\left\lceil M/(10\log N)\right\rceil.
$$
Then eventually
$$
 \frac{1}{z_h}\int\sum_{r\ge J}^{6V}
          H_r\frac{x^r}{(r!)^{5/2}}\,d\mu_B\ \le\ e^{-M/20}.
$$
This removes an additional range of ranks from L/lists (10)–(11).
The old lower endpoint was of order $V\ell^{33}\beta^{-3/2}/\log N$.
For **each** $r\ge h$, including $h+1$ and $h+2$, (R1) bounds the
integral of $H_r$ even after exponentially amplifying every retained
low pair. The price is still extensive in the logarithm. The desired
cutoff-uniform bound on $I(x)$ is open.

| Read | Main result | Scope |
|---|---|---|
| [pressure.md](pressure.md) | (P1)–(P2) transfer a sharp thermal estimate using a holomorphic determinant quotient, a free low-mode correction in the denominator and a rank-$2h$ correction in the numerator. | All fluxes, four AP signs and $0\le m\le1$ including the first odd coefficient at zero. This is a pressure estimate. |
| [depth.md](depth.md) | (D) sharpens the thermal auxiliary probability by grouping the existing finite expansion in blocks of 666 steps. | Supports the displayed power of $\beta$. The quotient also works with the original weaker power. |
| [ranks.md](ranks.md) | (R1)–(R6) give fixed-rank bounds, a smaller uncontrolled range and uniform local spectral readings. (R7), (Q1) and (R9) isolate the missing estimates by restored quartets or two nested counts. | The scalar is sufficient for the external list bound. No necessity for actual physical tags is assumed. |
| [Pressure.lean](Pressure.lean) · [Audit.lean](Audit.lean) | Finite product amplification, shell comparison, exact splitting at an intermediate floor and duplicate-slot algebra. | Lean 4.19.0 with Std only. The full analytic proof is on paper. |

## Exact problem

Take $N=32\cdot3^i$, $V=N^4$, $a^{-1}=32\cdot3^j$, with
$d=aN=3^{i-j}$ fixed and sufficiently large for the L physical lift.
Take $\beta/\log N$ in a compact positive interval. The original fitted
parameters when in this interval are included with no separate fit of
external sectors. Write $\ell=1+\log\beta$,
$\rho^2=\ell/\lfloor\beta^{1/12}\rfloor$, $w=a\beta^{-1/40}$.
The torus is cubical with periodic fundamental $SU(2)$ links. At zero
angle use a closed binary face field $B$ and
$$
 d\mu_B(U)=\prod_p W_\beta((-1)^{B_p}U_p)\prod_e dU_e,\qquad
 W_\beta(X)=e^{\beta\operatorname{Tr}X/2}
      \int f(V')f(X^{-1}V')\,dV' .
$$
Use probability Haar, unnormalized fundamental trace and the original
smooth bump of radius $1/240$. For the six periods $b_{\mu\nu}$ put
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2$. The three
products are independent as bit-counting functions on the 64 labels,
with one way to obtain one and three ways to obtain zero for each.
Thus there are 36 even and 28 odd labels. This counting gives no
probability law on labels. A link sign with the corresponding
coboundary changes the representative within a label. It preserves
adjoint hops and corrected faces, with pullback of any spectators.
This gives no equality between different flux partition functions.
The holonomies in the reference construction are auxiliary.

Use signed adjoint shifts with one AP cut on each of the four axes.
For the Hermitian Wilson kernel $H$ at height one set
$$
 D=(1+\Gamma\operatorname{sign}H)/2,\quad D_m=D+m(1-D),\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad p(m)=\operatorname{Pf}(CD_m),
 \quad c_i=[m^i]p(m).
$$
Use increasing site, spin, real adjoint color order, positive Berezin
exponent and $\operatorname{Pf}C=1$. There is one Majorana field.
The singular values of $D$ in increasing order **once per skew pair**
are $\sigma_1,\ldots,\sigma_{6V}$. The index and quaternionic pairing
give $s=\dim_{\mathbb C}\ker D/2\equiv h\pmod 2$,
with $s\ge h$. Each nonreal conjugate pair contributes a quartet of
complex slots or a multiple thereof. The mass polynomial is nonnegative
on $[0,1]$ and is oriented by continuation from $m=1$.
Writing $H_r=\prod_{j>r}\sigma_j$, use
$$
 c_h=H_h,\quad z_h=\int c_h\,d\mu_B>0,\quad
 I(x)=\frac{1}{z_h}\int\prod_j\max(\sigma_j,T_j)\,d\mu_B.
$$
The inequality on $z_h$ uses F/anchors past its common onset.
For $h=1$ the massless vacuum is identically zero. Every integral
of a deleted product retains the original gauge density, including
fields with $s>h$. Equations (R5)–(R7) explicitly specify the few
places that use a separately normalized probability.

For the physical application use L/lists (6)–(9) at the budget required
there for any fixed total radius. The clover or polar tags are as in
F/sources (16),(20),(21), equation rows first with the contact
subtraction, ordinary rows second, sources on the left. In the skew
frame $CD=Q(\bigoplus \sigma_i J)Q^T$, $J_{12}=1=-J_{21}$, the
ordinary $2r$-row coefficient selecting a set $I$ of $r$ pairs of
columns is $(-a)^r\det Q\,\det(V_o\bar Q_I)\prod_{j\notin I}\sigma_j$
for undilated rows $V_o$. Field order adds $(-1)^r$.
Grouping by lists precedes variation. The mixed exponential remains
in place. Only absolute upper bounds use $H_r$. We never divide the
marked source polynomial by a fieldwise vacuum.

## How far this reaches

The all-$A$ condition is equivalent to finiteness for each fixed rank
and root decay at growing rank of the L/lists (11) quantities.
One can now require these only for $r=h+2j<J$ using (R7) with $A=1$.
Indeed the omitted high ranks have $D_r^{1/r}\le N^{-1/2}$
eventually by the geometric base of (R4) and $M/r\le10\log N$.
As $r\to\infty$, necessarily $N\to\infty$. Include these ranks first,
use the neighboring-rank interpolation in §3 of [ranks](ranks.md),
then restrict again. A finite initial set of cutoffs past positivity
is harmless. Keep $x^{h/r}$ in the root of (R7), since $N$ need not
grow at any prescribed rate relative to $r$.
For example the first quartet needs a lower bound of order
$(a\rho^2)^{h+2}$ on $\mathbb E_{\nu_{h+2}}\sigma_{h+2}^2$ at $A=1$.
We do not have this, the full higher-rank products or a counterexample
to the clipped criterion. Nor does a positive sea mass or a computation
of equal label counts establish this massless estimate.

There is no conclusion about finite limiting relative flux weights,
the external exact massless normalized source law, calibration,
the faster volume limit, continuum reconstruction, interactions,
confinement, mass gap or milestone credit. This lane does not use
a positive-word hypothesis or change the maintainer's #1639 project.

## Sources and operator interfaces

All A and F paths below refer to the
[original input tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research).
A source cited by stem has the extension `.md`.
The precise blobs and earlier #907 input are in [pins.json](pins.json).

* A is `overlap_adjoint_20261205`. Use gauge_weight,
  measure_and_chiral, spectral_mass, nonabelian_center_index and
  overlap_spin_regulator_dec25 for the definitions and index. Pressure
  and depth cite the exact transport, segment and band inputs in place.
* F is `overlap_d11_nonexact_center_flux_20261226`.
  Use anchors (2), pressure §§2–4, sheet/split §4 and sources §§3–4.
  The fixed-side assumptions for the row lift remain those of L.
* P is the separate Pfaffian packet at local commit
  `b052ad2d600422a39d28ff89a068b74c13c8c0de`, especially
  degree and envelope (6). L is the separate low_list packet
  `74586ba7cadf0ff1af43efab241b58d87b858a72`, especially
  lists (5)–(11). Neither packet is incorporated into this branch.
* On the [frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter)
  the color interface is YM.CF.SU.matter on Slot through each and
  triple in Rep.lean. Pair.pairing and Pair.fullM supply the invariant
  symmetric color form in that basis. Our spectral argument is in an
  orthonormal real adjoint basis. The charge and orientation are fixed
  separately as in A and F.
* On the [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
  the interfaces in YM.CF are Lat.seam, hop, shift, frame and band in
  Lattice/Frame.lean, WilsonFrame.H0, H, gap and bounded in Operator/Gap.lean,
  Safe.polar_square, Safe.polar_star, polarity_scalar, WilsonFrame.overlap
  and gw in Lattice/Overlap.lean. In particular the positive branch in
  the single-mode test uses the safe scalar polarity. These are
  source-level interfaces. The present Lean file does not import a
  donor checkout or purport to formalize the matrix bridge.
