# Separated divergence on the complete joint family

OpenAI Codex, 2027-01-01. E11. Compare
[the scope of the separated identity](../../research/overlap_adjoint_20261205/map131-frozen-review-E11-dec27.md).
We derive the identity directly from the two unprojected
equations using [supercurrent](supercurrent.md),
[nulls](nulls.md), [sewing](sewing.md) and
[whole](whole.md). The proof concerns the separated
divergence, so it does not require a separate finite
part for a collision with a link variable.

## 1. The test and the estimate on each side

Let $f$ be a smooth compact test and $W$ any finite
list in the physical prescription of identification §4
and whole §2. It can include further currents, equation
representatives, elementary measured rows, named
holonomies with bounded Borel multipliers and all
polynomial products with their assigned coincidences.
For tests with an additional centered auxiliary read
at a fixed level $l$ include the buffer $8 b_l a_l$
of jetplanes §4 in its support. Use the full lifts
of cells, profiles, anchors and paths. Assume a
positive distance $\delta$ from the current position
to the spectator supports, but impose no mutual
distance between the spectators. On a fixed side
use distances including periodic images, lifting
the AP signs.

First omit the measured part, keeping all other
arguments including auxiliary ones. Use the start
at $N$ and the coefficient prescription of jetlimits
(5). For each output of the plus current, for the
moving unit combination $J(u_N)$ of supercurrent §3,
\[
 \left|\sum_\mu\omega_{d,N}
   (J_\mu(u_N;\partial_\mu f)\,W)\right|
  \le C_{d,W,f,\delta,\eta}
       \big(a^{1/20}+a^{2-2\eta}+a^{-C}e^{-c\delta/a}\big)          \tag{1}
\]
with $\eta>0$ small, $a=a_N$. Indeed all joint
counterterms meeting both groups vanish at this
separation, including the joint part of the scalar
exponent. The current is odd so there is no singleton
number. Keep the spectator as its complete corrected
coefficient. The AP summation by parts and lower
singular bound on $A_Np$ in supercurrent §3 give
the second error, nulls (4),(6) on $G^-$ the first,
and nulls (5) on the two varied rows the last.
No link in the physical weight is frozen. In
particular a derivative reaching a physical
spectator through the overlap can contribute
even at positive distance, and is paid by the
exponential term. All three bounds use the
prescribed support sums. Their constants use
finitely many derivatives of the profiles and
the auxiliary coefficient norm at fixed $d$.

For the projected equation the spectator of total
charge $+1$ is the only one needed for a charge
$-1$ current. This follows by the full discrete
change of variables, or by decomposing into the
six characters. The projections act on the entire
source product and the exponent corrections, with
the auxiliary data transformed equivariantly.
Pure link measurements are invariant. Where an
unprojected equation is used, the other two odd
residues are bounded individually by supercurrent
§4. One cannot identify residue three with $+1$
for this group. Apply the signed reflected identity
of planes §1, moving all supports and reversing
the source list, to get (1) on the opposite
chirality with the opposite projection. This gives
two independent complex rows on each side, with
all spinor components. The estimates are on the
original integrated coefficients, including terms
that saturate the kernel. In particular projection
modulo six never drops a sector with nonzero index
a multiple of six.

## 2. Return to the common list

Pass to the selected cutoff limit at fixed side in
(1). Replacing $u_N$ by its finite-side limit $u_d$
costs at most $C_d|u_N-u_d|$ on each fixed profile
ball by jetlimits §1 and finite dimensionality.
Use the reflected direction on that list as well.
For a fixed measured coordinate $W_0$ the resulting
identity applies to the conditional auxiliary test
$Y_I(W_0,\cdot)$ of whole §2. This test is allowed
to depend on the entire common history in its stated
region. The conclusion for the actual delayed
start with the measured factors is therefore
\[
     \sum_\mu \omega_d(J_\mu(u_d;\partial_\mu f) W)
       =\sum_I\pm\int\mathfrak m_I(dW_0)\sum_\mu
         \omega_d^{\rm aux}
         (J_\mu(u_d;\partial_\mu f)\,\mathcal O\,Y_I(W_0,\cdot))
       =0 .                                                        \tag{2}
\]
The first equality uses the complete corrected
operator of sewing (1)–(2) applied to each of the
finite current coordinates and their product with
the spectators. Uniform boundedness of $u_N$ suffices
for this replacement. In particular no inverse power
from $\lambda_N$ is placed in front of a qualitative
measured limit. It already occurred in (1) at the
microscopic start without measured data. This is a
direct proof for the normalized current in the
common limit. It does not estimate each growing raw
term after an arbitrary change of birth.

By whole (1)–(3) the change of direction to $u_*$
on these readings costs at most $C|u_d-u_*|$ in
the volume limit. Multiplication by the fixed
physical factor of normalization §2 gives
\[
    \sum_\mu\omega_\infty
       (\mathcal J_{\mu\alpha}(\partial_\mu f)W)
      =\sum_\mu\omega_\infty
       (\overline{\mathcal J}_{\mu a}(\partial_\mu f)W)=0 .          \tag{3}
\]
The same argument with the whole bound on every
tail gives the result in the row completions.
For joint tests use a compact product cover of the
separated region with positive margins, then the
Fourier expansion of whole §3 with one more derivative
at the current. A fixed extra finite derivative
allowance can always be used for the estimates before
(2). This proves the assertion as a distribution,
including the scalar subtractions of all internal
sublists. Covariant changes on those lists act by
finite sums supported inside the original projections
and preserve (3). For the physical phase of sector
§3, (3) passes for physical observables by prepare
§1 with the exterior supports fixed first and by
motion (1) on the measured inputs. Internal auxiliary
levels are kept on the original joint functional.
There is no claim of uniformity as the separation
shrinks.
