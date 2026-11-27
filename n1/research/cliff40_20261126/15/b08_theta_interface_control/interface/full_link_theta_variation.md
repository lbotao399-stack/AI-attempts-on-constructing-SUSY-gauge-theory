# Quantitative variation of the complete integer theta weight

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/theta_lattice`.  
Task: Issue 149 / `cliff40-15`, bounded original Wilson B08 continuation.  
Actual input: PR166 at `9b4dac37de58729ce0734963ab47e287e1cfee33`.  
Output scope: `b08-next40p32/interface/` in this workspace; additive research
publication under the coordinator's new packet. No earlier packet is edited.

The first missing estimate addressed here is a quantitative measure bound
for the charge-interface derivative in the complete theta Ward identity.
The previously proved Haar-null support did not supply this bound. The
argument below supplies it by counting zeros of complete Wilson determinants
along each full link circle. Every compact link, physical Majorana row,
source coefficient, and singular configuration retains its original value.

## 1. Exact statement and original normalization

Use the complete integer charge in
[the pinned theta construction](sources/integer_theta_extension.md),
equations (2)--(4a). Its sixteen complete fundamental kernels have
`8 N^4` rows. Each nonsingular diagnostic is minus half the full spectral
sign trace, and each singular diagnostic is assigned zero. The original
odd rule on the sixteen ordered integers defines Q and gives

\[
             Q(U)\in\mathbb Z,\qquad |Q(U)|\le4N^4.
\tag{1}
\]

The original current source fixes anti-Hermitian color generators and
left Haar derivatives, with no change of normalization:

\[
 T_a=-\frac{i\sigma_a}{2},\qquad
 \operatorname{tr}(T_aT_b)=-\frac{\delta_{ab}}2,\qquad
 X_{e,a}O(U)=\left.\frac{d}{dt}
       O(\ldots,e^{tT_a}U_e,\ldots)\right|_{t=0}.
\tag{2}
\]

Here `sigma_a` denotes the original Pauli matrix, and O is a smooth
scalar gauge coefficient of any original ordered source insertion.
All Haar factors have total mass one. For the calculations below,
`U(s)` means the complete configuration whose single indicated link is
`exp(i s sigma_a) U_e`; its other links are unchanged. The full circle is
`0 <= s < 2 pi`. In particular,

\[
 \frac{d}{ds}O(U(s))=-2(X_{e,a}O)(U(s)).
\tag{3}
\]

For a piecewise constant circle function, its *essential variation*
is the sum of the absolute one-sided jumps, including the circle seam.
Values assigned at isolated points do not enter this sum. This is exactly
the mass of its distributional derivative. The total variation of a
finite complex measure below is its usual mass, equivalently the supremum
of its pairing with continuous tests of absolute value at most one.

For every complete configuration, every link and color direction, and
every complex theta, the following circle bounds hold:

\[
\begin{aligned}
 \operatorname{Var}_{s\in\mathbb R/(2\pi\mathbb Z)}^{\rm ess}
                       q_\sigma(U(s))&\le8,\\
 \operatorname{Var}_{s\in\mathbb R/(2\pi\mathbb Z)}^{\rm ess}
                       Q(U(s))&\le128,\\
 \operatorname{Var}_{s\in\mathbb R/(2\pi\mathbb Z)}^{\rm ess}
                       e^{i\theta Q(U(s))}
 &\le256\left|\sin\frac\theta2\right|
       e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\end{aligned}
\tag{4}
\]

Consequently the distribution from the pinned Ward equation is a finite
complex measure, with the explicit probability-Haar bounds

\[
\boxed{\begin{aligned}
 \|X_{e,a}Q\|_{\rm TV}&\le\frac{32}{\pi},\\
 \|X_{e,a}e^{i\theta Q}\|_{\rm TV}
 &\le\frac{64}{\pi}\left|\sin\frac\theta2\right|
                 e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\end{aligned}}
\tag{5}
\]

At real theta the exponential in (4)--(5) is one. The bound vanishes
exactly at the integer multiples of `2 pi`, as the full phase derivative
does. No smooth-background, invertible-physical-fermion, or generic-crossing
hypothesis is used. The argument applies at every finite N for which the
declared complete periodic Wilson matrices are defined, and in particular
on the original `3 | N`, `N >= 36` B08 lattices.

## 2. Complete determinant degree along one link

Only the two full hopping blocks attached to the indicated oriented
edge change. Apart from the prescribed real probe seam sign, their
contributions to the complete Hermitian kernel are

\[
 -\frac12\gamma_5(1-\gamma_\mu)
                    \otimes e^{is\sigma_a}U_e,
 \qquad
 -\frac12\gamma_5(1+\gamma_\mu)
                    \otimes U_e^{-1}e^{-is\sigma_a}.
\tag{6}
\]

Their two site positions and all other matrix entries remain in the full
`8 N^4` matrix. Coincident endpoint positions on a small finite fixture
can only decrease the rank bounds below. The exact two-color identity is

\[
 e^{is\sigma_a}
   =\frac{1+\sigma_a}{2}e^{is}
                       +\frac{1-\sigma_a}{2}e^{-is}.
\tag{7}
\]

Each two-color coefficient in (7) has rank one. Each four-spin matrix
`gamma_5 (1 +/- gamma_mu)` has rank two: the Clifford relation makes
`gamma_mu` square to one, while anticommutation with a different gamma
matrix gives two eigenvalues of each sign. Thus each block in (6)
contributes rank at most two to each nonconstant frequency. After both
blocks are included,

\[
 \operatorname{rank}\bigl[\text{coefficient of }e^{is}
                           \text{ in }H_\sigma(U(s))\bigr]\le4,
 \qquad
 \operatorname{rank}\bigl[\text{coefficient of }e^{-is}
                           \text{ in }H_\sigma(U(s))\bigr]\le4.
\tag{8}
\]

This statement concerns the coefficients of the complete matrix; it does
not replace it by a matrix on fewer physical or diagnostic rows.

To pass from (8) to the determinant, expand the full determinant
multilinearly in its columns. A term taking more than four columns from
the coefficient of `exp(i s)` has linearly dependent columns and is
zero. The same holds for `exp(-i s)`. Every surviving term therefore has
net exponent between minus four and four. The full determinant is a
Laurent polynomial with precisely the bound

\[
 \det H_\sigma(U(s))
        =\sum_{j=-4}^{4}
          \bigl[\text{its complete determinant coefficient at }j\bigr]
             e^{ijs}.
\tag{9}
\]

Multiplication by `exp(4 i s)` turns (9) into a polynomial in
`exp(i s)` of degree at most eight. It follows from polynomial
factorization that either (9) is identically zero on the circle, or its
circle zeros have total vanishing multiplicity at most eight. A circle
zero has the same multiplicity in the real parameter s as in
`exp(i s)`, since the latter has nonzero derivative. The seam zero, if
present, is counted once. Polynomial zeros away from the unit circle
only reduce the available circle multiplicity.

The same argument proves a useful full physical-source statement.
The complete adjoint color transport along this circle has frequencies
`0, 2, -2`; each nonconstant coefficient has rank one. This follows
directly from the three-dimensional adjoint action of `exp(i s sigma_a)`:
the longitudinal color is fixed, and the two complex transverse
frequencies are `exp(2 i s)` and `exp(-2 i s)`. All three colors stay in
the transport. With the same two complete Wilson spin hoppings, the
physical Dirac coefficients at frequencies `2` and `-2` have rank at
most four. The full physical determinant has exponents between minus
eight and eight. Its complete skew matrix satisfies

\[
 [\operatorname{Pf}(C D_W(m;U(s)))]^2
             =\det C\,\det D_W(m;U(s)).
\tag{10}
\]

The Pfaffian is itself a Laurent polynomial. Its largest and smallest
nonzero exponents double when squared; their coefficients cannot
cancel in a square. Therefore its exponents lie between minus four
and four, and only even exponents occur. If it is identically zero,
the same bound is immediate. This is valid at every complex mass.
For every even complementary Pfaffian that gives an original source
coefficient, the corresponding frequency coefficient ranks are still
at most four. Applying the same full determinant-square argument proves
the same exponent bound for **every original source coefficient**.
The empty complementary Pfaffian is one. This is a statement about the
coefficients of the complete source polynomial, including all saturated
coefficients, not a change to the fermion integral.

## 3. A multiple zero controls the entire spectral jump

First suppose the determinant on a fixed circle is not identically
zero. Between its finitely many zeros the complete Hermitian kernel is
invertible. Continuity of the full spectrum makes its sign count,
and hence the integer diagnostic, constant on each intervening arc.

At one circle zero, let its full kernel dimension be the integer
`dim ker H_sigma(U(s))` at that zero. The nonzero eigenvalues there
remain of their original signs in a sufficiently small neighborhood.
Only that many eigenvalues can change sign. Every sign change alters
minus half the full sign trace by one. Thus the magnitude of the
diagnostic's one-sided jump is at most the full kernel dimension.

The kernel dimension is in turn at most the determinant's vanishing
order. To see this without any assumption of a simple crossing,
make one constant invertible change of basis in the complete matrix
whose first basis vectors span its kernel at the zero. Every entry
in those full columns vanishes at the zero. Analyticity factors one
power of the local parameter from each such column. The full
determinant consequently vanishes to at least the kernel dimension.
All other columns and all rows remain present. Therefore

\[
 \left|q_\sigma(U(s+))-q_\sigma(U(s-))\right|
 \le \dim\ker H_\sigma(U(s))
 \le \operatorname{ord}_s\det H_\sigma(U(s)).
\tag{11}
\]

Summing (11) over the circle zeros and using (9) proves the first
bound in (4). Tangencies, simultaneous eigenvalue crossings, and
multiple polynomial zeros are all included. Equality between kernel
dimension and order is not required.

If the determinant is identically zero on a circle, the declared
diagnostic is zero at **every** point of that circle. Its essential
variation is zero. This handles that entire degenerate fiber directly,
even when some other diagnostic on the same fiber is nonsingular.

At an isolated zero on a nonidentically singular fiber, the assigned
value zero can differ from both one-sided limits. A resulting
point-value spike does not change either the distributional derivative
or the integral on that circle. Its assigned value is preserved.
No claim is made that the ordinary pointwise partition variation,
which can count a spike twice, satisfies the first bound in (4).
All subsequent variation statements are the essential, distributional
ones just proved.

## 4. The sixteen-index rule and the exact periodic factor

The original rule (4a) is exactly the ninth ordered value of the
seventeen entries

\[
             (q_\sigma:\sigma\in\{+1,-1\}^4),\quad 0.
\tag{12}
\]

Indeed, if the original eighth value is positive, inserting zero
makes that eighth value the ninth entry; if the original ninth value
is negative, it remains the ninth entry; otherwise zero is the ninth
entry. This also covers equality at zero and repeated indices.

An ordered middle value changes by at most the largest change of
an individual entry. To prove this, if each new entry is within a
fixed nonnegative distance of its old value, coordinatewise ordering
places the new middle value between the old middle value minus and
plus that distance. Applied to the two sides of a common circle
crossing, this proves

\[
 |Q(U(s+))-Q(U(s-))|
    \le\max_\sigma|q_\sigma(U(s+))-q_\sigma(U(s-))|
    \le\sum_\sigma|q_\sigma(U(s+))-q_\sigma(U(s-))|.
\tag{13}
\]

The sixteen nonidentically singular determinant zero sets have a
finite union. Each identically singular diagnostic is the constant
zero entry in (12). Sum (13) over this union and use (11):

\[
 \operatorname{Var}^{\rm ess}_s Q(U(s))
       \le\sum_\sigma\operatorname{Var}^{\rm ess}_s q_\sigma(U(s))
       \le16\cdot8=128.
\tag{14}
\]

To treat the complex theta phase with its exact periodicity, compare
two adjacent integer charge values. Their phase difference is

\[
 |e^{i\theta(k+1)}-e^{i\theta k}|
 =2\left|\sin\frac\theta2\right|
       e^{-(k+1/2)\operatorname{Im}\theta}
 \le2\left|\sin\frac\theta2\right|
       e^{(4N^4-1/2)|\operatorname{Im}\theta|},
 \quad -4N^4\le k\le4N^4-1.
\tag{15}
\]

Telescope through every intervening integer between the two
one-sided charges. The bound in (15) is multiplied by the absolute
integer jump. Summing and using (14) proves the last bound in (4).
This derivation includes arbitrarily large jumps and preserves the
exact zeros at `theta in 2 pi Z`. It does not replace the finite phase
jump by the ambiguous pointwise product `i theta exp(i theta Q) X Q`.

## 5. From full circles to the probability-Haar derivative

We now prove a bounded measure statement on the full configuration
space, including degenerate fibers. No regular hypersurface
parametrization or unproved codimension assertion is needed.

The original definition of the distribution is

\[
 \langle X_{e,a}e^{i\theta Q},O\rangle
       =-\int dU\,e^{i\theta Q(U)}X_{e,a}O(U).
\tag{16}
\]

Haar invariance allows averaging its integrand over the same complete
circle through every base configuration. Fubini's theorem applies
since the phase is bounded and the test is smooth on a compact space.
Using the sign and factor in (3), followed by the elementary
piecewise-constant circle integration by parts, gives

\[
\begin{aligned}
 \langle X_{e,a}e^{i\theta Q},O\rangle
 &=\frac1{4\pi}\int dU\int_0^{2\pi}
        e^{i\theta Q(U(s))}\frac{d}{ds}O(U(s))\,ds\\
 &=-\frac1{4\pi}\int dU
       \sum_{s\text{ a one-sided phase jump}}
       [e^{i\theta Q(U(s+))}-e^{i\theta Q(U(s-))}]\,O(U(s)).
\end{aligned}
\tag{17}
\]

The second line can equivalently be read as the circle Stieltjes
integral of the essential derivative measure. Its measurability
follows from the first line; no measurable labeling of individual
polynomial roots is required. The seam jump is included. Each
identically singular probe has already been treated as its declared
constant zero diagnostic. Isolated point values do not alter either
line. The outside integral in (17) is still the original full
probability Haar measure; this averaging introduces no new physical
ensemble or conditional cutoff.

Taking absolute values in (17) and applying (4) proves that (16) is
bounded by the right side of (5) times the uniform norm of O.
It therefore extends to continuous tests and is a finite complex
Radon measure. The same calculation with Q in place of its phase
gives the first line of (5). The denominator `4 pi` in (17) contains
both the normalized circle average `1/(2 pi)` and the generator
factor `-1/2`; using `1/(2 pi)` here would give the wrong physical
normalization. The measure's sign is also fixed by (17).

For a nonnegative continuous gauge weight w, the same proof applied
to `w O` and then measure duality yields the useful weighted interface
inequality

\[
\boxed{
 \int w(U)\,d|X_{e,a}e^{i\theta Q}|(U)
 \le\frac{64}{\pi}\left|\sin\frac\theta2\right|
          e^{(4N^4-1/2)|\operatorname{Im}\theta|}
          \int dU\,\sup_{0\le s<2\pi}w(U(s)).}
\tag{18}
\]

The supremum is over one full link circle while every other link is
fixed. Thus a companion positive-weight circle estimate can be inserted
directly in (18), retaining the full Wilson weight and physical
Pfaffian. This theorem itself does not replace that supremum by an
unproved partition-function bound.

There are `4 N^4` original links and three color directions per link.
Summing the actual directional measure masses gives

\[
 \sum_{e,a}\|X_{e,a}Q\|_{\rm TV}\le\frac{384N^4}{\pi},
 \qquad
 \sum_{e,a}\|X_{e,a}e^{i\theta Q}\|_{\rm TV}
 \le\frac{768N^4}{\pi}\left|\sin\frac\theta2\right|
              e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\tag{19}
\]

These are sums of directional masses in the normalization (2).
They are not a claim that a renormalized local defect vanishes in
a continuum limit.

## 6. Every theta derivative remains a finite measure

For any integer charge value, its level-set indicator has circle
jumps bounded by the absolute jumps of Q: an indicator change of
one requires a nonzero integer charge jump. The argument in (17)
therefore gives a finite derivative measure for each of these finitely
many indicators. The exact finite integer Fourier representation of
the original phase then shows that `theta -> X exp(i theta Q)` is
entire with values in finite complex measures. Consequently

\[
 \partial_\theta^k X_{e,a}e^{i\theta Q}
       =X_{e,a}[(iQ)^k e^{i\theta Q}]
\tag{20}
\]

for every nonnegative integer k, now as equality of measures rather
than only distributions.

For `k >= 1`, the exact elementary difference estimate
`|(k_0+1)^k-k_0^k| <= k (4 N^4)^(k-1)` for consecutive integers in
the interval (1), together with (15), gives the explicit bound

\[
\begin{aligned}
 \|\partial_\theta^kX_{e,a}e^{i\theta Q}\|_{\rm TV}
 \le\frac{32}{\pi}\Bigl[&
 k(4N^4)^{k-1}e^{4N^4|\operatorname{Im}\theta|}\\
 &+2(4N^4)^k\left|\sin\frac\theta2\right|
             e^{(4N^4-1/2)|\operatorname{Im}\theta|}\Bigr].
\end{aligned}
\tag{21}
\]

To check the difference estimate, apply the integral of the derivative
of the real polynomial `x^k` between the two integers; the whole unit
interval remains within `[-4 N^4,4 N^4]`. For the phase-polynomial
product, first change the power while holding its new phase, then
change the phase while holding its old power. Telescope through the
whole charge jump, use (14), and divide by `4 pi`. For `k=0`, use
(5) directly. Formula (21) does not incorrectly set positive-order
theta derivatives to zero at an integer multiple of `2 pi`.

## 7. Relation to the full Ward functional and remaining scope

The source-pinned complete identity retains

\[
 \frac{g}{Z_\theta}\int dU\,d_C\lambda\,e^{-S_{\rm total}}
       \left[\sum_{e,a}v_e^a X_{e,a}e^{i\theta Q}\right]O
\tag{22}
\]

with its original odd order, cubic defect, contacts, thermal seam and
all source coefficients. Equations (5) and (18) prove that each
coefficientwise distribution entering (22) is a finite measure with
an explicit local-link variation bound. Any estimate on (22) must
also control its smooth physical coefficient and its actual vacuum
denominator. Those weighted and normalized estimates are supplied,
when proved, by the companion work, not by deleting a charge interface.

The proof does not claim that a diagnostic zero is a physical Majorana
zero. It uses no physical inverse and keeps saturated source
coefficients, including those at physical zero modes. It establishes
neither the missing absolute original current determinant margin nor
the actual tuned mass domain. It also establishes no rough-field
locality, interacting continuum theta identification, anomaly matching,
positive transfer at nonzero theta, or milestone score increment.

All imported source bytes and their exact blobs at the actual input
are listed in [the source registry](source_registry.json). The
determinant-degree, multiplicity, median variation and Haar estimates
above are proved in this note. A finite calculation, if attached,
checks only its declared complete matrix and scalar fixtures; it is
not the arbitrary-volume proof.
