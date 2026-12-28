# Sharp windows on a charged bilinear against two retained gluino rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **0859053e07c8f1e111c2eaa049679992c654756a**.
Map 1.34.0, ledger **8fbec700aa52d0577beda717670de3bf9ebd3e2b**.
Use the following results in this directory.

* [Four-sign law §§1–2](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.
* [Four-sign limits §3](overlap_spin_limits_dec25.md)
  **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
* [Integer charges §§1–3](overlap_charged_charge_dec25.md)
  **113d6f840526e4684b891dbfd6d36ed68a916771**.
* [Conditioning (1)–(5)](overlap_charged_transport_dec25.md)
  **78d58c4e625f6eebd70bb0d34e15bec3a3627bf3**.
* [Joint family §1](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Density (1)–(3)](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Common ket](overlap_window_target_dec25.md)
  **32d67392159a50c572489d3389956158a7ec97e8**.
* [Positive test (1)–(3)](overlap_window_positive_dec25.md)
  **dcb999392bb46e7bcb22cb2fc26150c3fad010a3**.
* [Pair positivity (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Single pair (1) and §2](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Kernel rule (1)](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.
* [Smooth bands §§1–3](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.

## 1. A mixed two-point limit

Use the fitted massless sequence of Four-sign limits §3 at a fixed
physical period $d=3^i$. Take spin antiperiodic in **all four**
directions, trivial center background, all components of the original
gauge integral, one Majorana field and the original denominator
$\mathcal Z$. Keep the same target, displacement and bare coupling as
in that section. Put $a=a_N=(n_0L^N)^{-1}$. Fix $s\ge0$. Let $A$ be the
history from $s$ through zero with reference law $\lambda$ of Density.
Write $B=B_s$ for the actual output rows in cell units and
$J=J_{\rm spin}$. The following two insertions use centered source
order on the **same** ket.

* At the output take two arbitrary rows of the retained gluinos at
  levels $l\le s$. Bounded Borel coefficients on $A$ are allowed.
  In particular one can take a gauge singlet bilinear in one cell.
  The fixed field conversions $a_l^{-3/2}$ may be included.
* At microscopic birth $N$ use the charged test of sign $\tau=\pm1$
  summed at physical positions $x=ao$ with a scalar profile. Its
  contribution at a site before that profile is
  $$
       q_N \tau\sum_{e\ {\rm at}\ o,\tau}(eX)(\bar e JX),
       \qquad q_N=a^4\|C_{N,0}\|/h^2.                             \tag{1}
  $$
  Here $e$ ranges over the first spin coordinates of the three
  color lines and $C_{N,0}$ is the inverse transport on the two
  charged orientations. This $q_N$ has the convention of Positive
  test, independent of symbols for ratios in current fits.

On invertible fields resolve each of the two possible crossing
contractions by the singular height $c$ of the original $D$, in the
order of the two output slots. There are two matchings, with the same
ordering of the heights. On a singular field keep each compulsory
kernel pair at zero. Use indicators of intervals in $c/a$, independently
on the two contractions. Include either choice of an endpoint, even
a singleton. The statements include the constant multiplier one and
uniform limits of step functions. More generally one can include
simultaneously any **countable preassigned** list of deterministic
units $u_N>0$ in place of $a$, including $q_N$, and finite products of
these tests on a line.

**Claim.** On a common further selection of the joint family, the
filtered coefficients converge for every such choice. Allow the
product of any bounded Borel function of $A$ with a continuous
profile on the torus, or the indicator of a coordinate box with any
fixed faces and either boundary convention. The same holds for sums
and uniform limits of these products. Include also bounded functions
measurable in $A$ and continuous in position. No positive distance
between the insertions is needed.

After this selection and limit, shrink either or both cutoffs in
$c/a$ to zero. All four low and complementary assignments have
limits, independently of their relative rates. The sum recovers
the original centered coefficient. The low term can survive. In
particular no atom is halved by a boundary convention. The assertion
also holds for the two fixed reference orientations of the charged
columns, on the same selection.

This gives a different pair of insertions from Smooth bands. One
positive square now controls each *whole spectral resolution*.
We do not require a Lipschitz estimate for a jump of a spectral
projector.

## 2. The two positive controls

The common-ket identity and Positive test are used here with the four
transitions. We spell out the changes to their inputs. The history
density, centered birth with two output labels and conditioning below
$s$ are those of Four-sign limits §3, D02.2. The signed maps $B_l$ are
real and spin blind. Reversing a lifted path preserves its seam factor
and composing paths multiplies them. In the integer-charge estimate
the costs, slot counts, common guards and exceptional supports are
unchanged. Multiplication by a real sign preserves each integer charge,
including for a winding slot. On the regular flat reading use the
lifted symbol at zero as in Conditioning §1. It reads Taylor coefficients
on the cover and requires no zero mode on the spin torus. Reflection
of one spatial axis preserves the four-sign character, including the
reversed cycle whose sign is its own inverse. Reflect the lifts and
use the same averaged placements there. The flat two-slot pairing
at a common root loses both local frame signs. Thus the antilinear
isometry still exchanges the charged readings of the actual transferred
columns. Conditioning (1) and the wrong-charge estimate (2) persist,
so its singular-value argument (4)–(5) applies. This uses the fitted
four-sign history throughout. The same proof on the earlier thermal
sequence uses the original inputs separately.

In particular the numerical reference vectors
$\|C_{N,0}\|C_{N,0}^{-1} e_\tau$ are uniformly bounded, with uniformly
bounded inverse change of basis. Pass to their simultaneous limit.
By the quarter turn there is no linear scalar for this mark. There is
no higher preimage of a list of length one. Consequently (1) is an
allowed direction with the same bounded reference cost. The two
output letters are taken on the open ket before any raw contacts are
restored. All their permutations past the complete pair have even sign.

Write $p_0$ for the microscopic Pfaffian, $d\mu$ for the gauge and
history integration before this weight and
$\mathbb E_0=\mathcal Z^{-1}\int p_0\,d\mu$. On $p_0>0$ let
$K=D^{-1}-1$. For any nonnegative $Y(A)$ we have
$$
       q_N\mathbb E_0 Y\,\|B K\|_{\rm HS}^2
                  \le C_{s,d}\int Y\,d\lambda .                   \tag{2}
$$
Indeed sum (1) against the complete output lines of opposite sign
with their source signs. Single pair (1) and unitarity of $C$ give
half the chirality-restricted square in (2) after integration on
$p_0>0$. Pair positivity on every draw gives a nonnegative extra
term. The bound on the sum including that term is Density (1)–(3)
at profile one, on the finitely many output coordinates. Add both
signs. This is the argument of Positive test, with no change of
denominator.

We also need the same-sign analogue on the singular part. For either
output chirality $\sigma$, form the positive measure
$$
     \frac{q_N}{\mathcal Z}\int_{p_0=0}
        \sum_{f,e} P(f,e)\,\delta_{(A,x_e)}\,d\mu,                 \tag{3}
$$
where $f$ runs over first coordinates of output lines of sign
$\sigma$ pulled back by $B$, and $P$ includes **both** line signs.
Its marginal on $A$ is bounded by $C_{s,d}\lambda$ for both choices
of $\tau$, by the identical density bound on the unrestricted positive
coefficient. In a fixed output basis the quadratic form in $f$ is
positive Hermitian, by pair positivity for every first row. Its trace
is twice the sum over first coordinates, since taking the second
coordinate first gives the same signed pair. Polarization therefore
controls **all** ordered rows of this chirality by (3) with their norm
costs. A second arbitrary row is the partner of some first row.

The index and pair multiplicities in Four-sign law §2 force at
least four complex kernel coordinates on a singular field. By the
kernel rule all four must be filled here. Thus equal output
chiralities leave precisely $(2,2)$ for opposite lines and $(4,0)$
or $(0,4)$ for equal lines. Mixed output chiralities give zero by
even multiplicity. These terms are carried intact with both spectral
arguments zero. In particular (2) has caused no loss of a singular
contribution in the equality.

## 3. Ordered filters and an orthogonal resolution

At $p_0>0$ let $E_c$ be the orthogonal projector at each distinct
positive singular height. For a scalar multiplier $b$ define
$$
      Z_N(b)=\sqrt{q_N}\sum_{c>0} b(c)B E_c K C^{-1}.              \tag{4}
$$
This acts into the fixed output coordinate space. Use the norm
squared $\mathbb E_0\|\cdot\|_{\rm HS}^2$ and take the column index
at the fine site. The full resolution is orthogonal in this
Hilbert space. In fact for each draw the product of the matrix at
$c$ and the adjoint at $c'$ is zero for $c\ne c'$, since
$KK^\dagger=|D|^{-2}-1$. Thus for a nonnegative $Y(A)$
$$
 \begin{aligned}
  \mathbb E_0 Y\|Z_N(b)\|_{\rm HS}^2
      &=\int |b(c)|^2\,d\rho_{N,Y}(c),\\
  \rho_{N,Y}
      &=q_N\mathbb E_0 Y\sum_{c>0}
                       \|B E_c K\|_{\rm HS}^2\delta_c,\\
  \rho_{N,Y}((0,1])&\le C_{s,d}\int Y\,d\lambda.                    \tag{5}
 \end{aligned}
$$
This holds for jumps, including at a repeated height. The entire
matrix at that height is selected together. No weight at $c=1$
arises from the centered inverse.

For example take one output line with sign $-\tau$ and its partner.
For real filters $b,b'$ on those two rows, write $(u_b,v_b)$ for
the two entries of its first row in (4) at $e,\bar e J$. The second
row with its own filter is $(-\bar v_{b'},\bar u_{b'})$. Indeed
$E_c$ intertwines the same quaternionic structures as in Single
pair. The exterior sign of the two crossing matches and the product
of the line signs give the signed expression
$$
          u_b\bar u_{b'}+v_b\bar v_{b'} .                          \tag{6}
$$
This keeps the ordered terms even when both matches occur in
one positive quartet. Complex weights on the second row enter
linearly, by conjugating the filter inside the barred entries.
For general ordered output rows form the matrix $M$ with those
rows of (4) using $b,b'$ respectively, on the ordered columns
$e,\bar e J$. With only the microscopic sign the centered
coefficient inside $\mathbb E_0$ is $-\tau\det M$. Indeed the
two matches in the four-slot Pfaffian are $-M_{11}M_{22}$
and $+M_{12}M_{21}$. Multiplying by the additional output line
sign $\sigma=-\tau$ gives $+\det M$ in (6). Equal signs give zero
on this stratum, and mixed output chiralities leave an unmatched
slot.

After summing over fine lines with a profile $g(A,x_e)$, (6) and
the polarized entries are bounded bilinear pairings of the vectors
(4) with a multiplication operator of norm at most $\|g\|_\infty$.
Any fixed spin pairing or choice of coordinates has bounded norm.
In the estimates take the complete output matrix and absorb the
two bounded row norms. In particular the response to replacing
one multiplier by a difference $b-\widetilde b$ costs at most
$$
     C\|g\|_\infty\|b'\|_\infty
          \left(\int |b-\widetilde b|^2\,d\rho_{N,1}\right)^{1/2}.  \tag{7}
$$
For bounded filters, replacing the profile by a difference with
pointwise bound $Y(A)$ costs $C\int Y\,d\lambda$, using (5) on both
legs with the same $Y$. The singular part satisfies this last
bound by (3). In particular a row at level $l<s$ can be used with
the actual substitution $B_{l,s}(A)$, since these matrices are
bounded and converge pointwise in the common reference variables
by Density §3. Their limiting entries may be used after paying an
error tending to zero in $L^1(d\lambda)$.

## 4. One selection for all sharp boundaries

We give the details because a diagonal argument on rational
cutoffs alone can miss a surviving discontinuity.

For a finite family of positive measures of bounded masses varying
with $N$ on a compact interval, pass to weak limits and mark the
endpoints, a countable dense set and **all atoms** of the limits.
For a countable family do the same by a diagonal selection. Also
take the limits of masses of intervals with marked endpoints,
including singletons and both endpoint conventions, by another
diagonal selection. For any other endpoint $r$, choose marked
endpoints on its two sides arbitrarily close. The limsup mass of
the closed intervening interval is bounded by its limiting measure
by the closed-set inequality. This tends to zero since $r$ is
unmarked. This argument approximates each requested endpoint for
each particular measure. It makes no assertion of uniformity over
uncountably many measures.

Apply this first to the pushforwards of $\rho_{N,1}$ under
$c\mapsto c/u_N$ on $[0,\infty]$, compactified by $v/(1+v)$, for
the stated list of units. Use the countable algebra of marked
intervals on each axis. For a product of their indicators the
error on replacing arbitrary endpoints is bounded in squared
norm by the sum of the corresponding marginal errors. By (7)
it suffices to make one selection for this countable list of
vectors. Use rational complex linear combinations, then complete
by uniform approximation. All of this concerns the positive
heights. On (3) simply evaluate the desired filters at zero.

For each vector on the countable list form the position measure
by summing the squared norms of its columns at each site and taking
$\mathbb E_0$. Include the position marginals of (3). Their masses
are bounded by (3) and (5). Apply the same interval construction
to each of their four coordinate marginals with a fixed seam,
using representatives in $[0,d)$ inside $[0,d]$. Thus arbitrary
box faces can be replaced by marked ones. The squared error for
a vector restricted by the box is at most the sum of the four
strip masses, and for (3) use the same sum without a square root.
This step uses no translation invariance at a fixed retained
history.

Finally select the bounded scalar pairings with the two output
coordinates in a basis, the countable filters and boxes, continuous
profiles from a countable uniformly dense set and simple history
multipliers from a countable dense subset of $L^1(\lambda)$.
Include the polarized entries of (3). Existence follows from the
bounds above and the standard Borel reference probability.
Extend first on these filters to all bounded Borel history
multipliers by the $L^1$ estimate, then to all fixed boxes by
Cauchy–Schwarz in the strip errors. Extend to arbitrary fixed
filter boundaries by (7). Continuous profiles extend by the
supremum bound. For a bounded profile measurable in $A$ and
continuous in $x$, approximate in $L^1(\lambda;C(\mathbb T_d^4))$
by simple functions. Measurability into the separable continuous
function space follows by testing a countable dense set of
positions. The same $L^1$ estimate applies. We can include all
fixed periods and resolutions by a countable diagonal selection.

## 5. Removing the cutoff before shrinking the window

For a unit $u_N$ let $L_N(t)$ select $0<c/u_N\le t$ on (4).
After §4 the following nondecreasing function exists at every
$t>0$ and has a finite right limit at zero,
$$
       F(t)=\lim_N \rho_{N,1}(\{c:0<c/u_N\le t\}).
$$
For $0<t<t'$ the limiting squared norm of the difference of
the two vectors is exactly $F(t')-F(t)$ by (5). It tends to zero
as both endpoints decrease to zero. For the open upper endpoint
the same reasoning applies, with the same limiting mass at the
bottom by squeezing between $t/2$ and $2t$. In particular there
is a Cauchy estimate also for the difference between conventions.
The complementary vectors are the full vector minus the low one,
so (7) gives all four claimed limits, also with different units
on the two rows. If the sharp transition is replaced by a bounded
fixed regulated profile equal to one below $t$ and zero above
$2t$, the limiting squared difference from the sharp filter is at
most a constant times $F(2t)-F(t/2)$. Include the whole zero term
of (3) in low-low for every positive threshold. Bilinearity then
gives the original unfiltered coefficient without interchanging
limits. For continuous profiles this sum agrees with the centered
joint-family limit, first on smooth profiles and then by the
uniform bound. For boxes the sum is the limit of their original
uncut readings along §4.

One further conclusion holds at constant position profile.
After the complete color and spin sum, distinct positive heights
are orthogonal even before averaging by (5) and (6). This is
also true for the polarized entries, since $K$ reverses chirality
and all columns used by the nonzero row are in the opposite
space. The resulting diagonal spectral measure has bounded
variation by (5), including bounded history multipliers. For
a varying profile the two ordered heights need not agree.
We prove convergence on products of sharp intervals there,
without claiming a variation bound on arbitrary joint partitions.

These arguments cover the centered charged mark at birth $N$
with the auxiliary pair and $A$. They do not replace a bare
two-row coefficient $B K C^{-1}B^T$ by an inverse square.
The latter two-row window, the neutral and odd marks, other
births and uniformity as $s$ or $d$ increases remain separate
problems. No grade change is requested.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
