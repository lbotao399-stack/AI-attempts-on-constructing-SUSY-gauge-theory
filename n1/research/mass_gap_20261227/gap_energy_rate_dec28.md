# Summable approach of the vacuum energy on the full sequence of periods

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Input 7b258822bdd54612cf40b6be581e7d08d50c4f09. Adjoint overlap D08, D09,
the vacuum selection of F05 and its use in the Xu application.

## 1. Statement

Keep Denominator §1 and Vacuum §§1, 5 with their construction
hypotheses, including their [November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
In particular the physical torus A is antiperiodic for spin on
**all four** axes, with periodic links, zero angle, trivial center
background, the original collar, one massless adjoint Majorana
half-overlap, all index components with their saturations and
the physical denominator. Limits in depth are taken separately
at each fixed physical period. Use $d=3^i$, $I=[0,R_x/8]$,
$I'=[C_1,R_x/8]$ with the volume shift of Vacuum (15).
Use the constants, current normalization and one-box algebra of
Vacuum (8), (19)–(21) and Trace §1. Denote the algebra coefficient
by $a>0$ and the mesh by $a_s$. The subscript $i$ on the energy
refers to the physical side. Write $e_i=-m_i/a$ and
$e_i^-=\max(0,-e_i)$.

Choose the common depth sequence of Vacuum §5 before fixing the
displacement $\delta\in I$. Its shift by $lK$ levels is labelled
by $[l]$, $l\ge0$. Write $r_i$ for the compensated ratio of the
magnetic P and physical A vacua at **equal** side $d$, and
$u_i=-d^{-4}\log r_i$. As in Vacuum, the denominator of P in this
ratio uses the A scalar. This $u_i$ is a pressure difference,
distinct from a scalar of the integration.

**Theorem.** For each $0<\epsilon<2$ and all sufficiently large
$i$, uniformly in $l$ and the allowed choices of limits,

$$
 \begin{aligned}
      \sup_I (e_i^{[l]})^- &\le C_\epsilon\, d^{-2+\epsilon},\\
      \sup_{I'}u_i^{[l]} +\int_{I'} |e_i^{[l]}(\delta)|\,d\delta
                  &\le C_\epsilon\,d^{-2+\epsilon}.
 \end{aligned}
 \tag{1}
$$

In particular for almost every $\delta\in I'$ and simultaneously
for every fixed shift $l$ and every $\alpha<2$,

$$
      \sum_{i\ \mathrm{large}} 3^{\alpha i}
             |e_i^{[l]}(\delta)|<\infty .
 \tag{2}
$$

Thus at those couplings the energy tends to zero along the
**whole sequence of periods**, with the cutoff limits prescribed
as above. With Denominator (1) this removes both the energy and
the deficit subsequence choices from Application §1. Subsequences
to obtain limits of fields and of the remaining data are still
allowed. This does not assert convergence of the fields along
every period or a common exceptional set for uncountably many
original cutoff sequences.

The first line of (1) uses no comparison with the P torus of side
$d$ after the denominator estimate. Its analytic ingredient is a
one-sided Taylor estimate for the current correlation. It also
improves the power $2/5$ in Sign (15) in four-space, under the
hypotheses there. We give that version in §6.

## 2. Uniform current estimates in boxes

All constants in this section can be chosen independently of $i,l$
and $\delta\in I$ for $d$ sufficiently large. Denominator (1)–(2)
bounds the deficits of **all** the boxes under consideration.
The term from the vacuum in the estimates of Volume (4)–(7) can be
taken with the same $w_*$ there. At a given displacement one may
use a further subsequence for any fixed box. The formulas for the
energy on the interval will be applied only after identifying it
with the logarithmic derivative, which is independent of these
further choices.

Normalize the A current at level zero by $|u|=1$ as in Current (16)
and use its reflection image $\bar J$. In Vacuum (20)–(21) one
can choose a single sufficiently high but fixed level $q_*$.
Indeed the error in (20) is controlled by a quantity tending to
zero plus $C_\ell L^{-2q_*} e^{(H_*+M+1)(\ell/a_0)^4}$.
The finitely many comparisons with nonzero free values in (21)
therefore hold with the same tolerance. The products in Powers (3)
and their inverses through the fixed level are bounded, and (21)
gives

$$
                a\ge c>0 .
 \tag{3}
$$

The same reasoning or Vacuum (19) bounds $|m_i|$ and (9) of
Denominator bounds $|e_i|$. There is no normalization by a
vanishing vacuum component of a bare source.

Use the spin matrices $\mathsf S=\mathsf C\gamma_4$ and $t^\mu$
of Charges and define on the lift

$$
 g_\mu(x-y)=\sum_{\alpha,\dot\alpha}
       \mathsf S_{\alpha\dot\alpha}\,
       \omega_i\big(\bar J_{\mu\dot\alpha}(x)J_{4\alpha}(y)\big).
 \tag{4}
$$

The translation and reflection statements at fixed period are
those of Trace §1, Products and Hierarchy. They apply at any
chosen cut after translating tests and keeping the seam signs.
We prove the following bounds with $r(x)$ the smaller of one
and the Euclidean distance to $d\mathbb Z^4$. For any fixed
multi-index $\lambda$ and $\eta>0$,

$$
        |\partial^\lambda g_\mu(x)|
             \le C_{\lambda,\eta}\, r(x)^{-7-|\lambda|-\eta}
                   \qquad(x\notin d\mathbb Z^4).
 \tag{5}
$$

The details below give the uniformity in the box and justify
using smooth point values at times on both sides of zero when
the spatial arguments differ.

### A finite-period proof of (5)

We use Sign §§1–3 with two changes. The denominator now works on
each large torus. We use only odd current fields, implementing a
derivative by **two** current fluxes. This avoids any uniformity
assumption on choices of representatives of higher fields.

*Smears.* Consider a fixed finite list of components of $J,\bar J$
with profiles
$a_{q_j}^{-4}f_j((x-z_j)/a_{q_j})$, $q_j=q+n_j$, $n_j\ge0$,
in unit rescaled balls. Bound their $C^5$ norms in those units
and separate the supports by at least $2c_0 a_q$ with fixed
$c_0>0$. For each sufficiently small $\rho>0$ the estimate is

$$
       C_\rho a_q^{-7k/2-\rho}
          L^{(3/5+\rho)\sum_j n_j}
 \tag{6}
$$

for the absolute expectation of the product of $k$ smears.
Here and in this proof $k$ denotes the number of labels whenever
used in a product bound. Use Short (2) with the current lift.
The column at $q_j$ for a level-zero current with its profile
unnormalized has size at most
$C_\gamma a_{q_j}^{1/2-\gamma}$ by Powers (3). Indeed one
uses $a_{q_j}^4 C_{q_j,0}$ and $w=7/2$.
There is no scalar on one odd label. The factor from using
the normalized profile is $a_{q_j}^{-4}$. On columns of size
one Sign (4)–(7) gives a scale polynomial times
$\prod_j L^{(-29/10+\gamma)n_j}$ for arbitrarily small
$\gamma>0$. Combining the two factors gives (6), absorbing
the scale polynomial with the chosen slack. This computation
uses the actual current and its conjugate, without passing to
a four-space field.

Here is why the application of Sign, Lemma 2 is uniform on the
finite tori, also for centers depending on $d$. For each fixed
number of labels take a fixed admissible side $\ell$ of Volume
§1, large enough to place all centers away from all faces by a
fixed positive amount. To see existence, vary the common offset
on each axis in steps of $a_0$ modulo $\ell$. The excluded length
per center, enlarged by two mesh steps, can be made less than
$\ell/(2k)$. The period has an even number of cells per axis
for all large $i$. Lift a cell at a seam as in Hierarchy §4.
Only the small mutual separation within a cell and the distance
to its faces enter the fine estimates. In fact the recursion
in Sign, Lemma 1 holds prior to any volume limit. When filling one
cell pattern as in its Lemma 2, different filled cells have the
same fixed margin. The cover for $m$ distinct cells of that pattern
is at least $c(m-1)L^{19s/20}$ at level $s$, with the torus
distance. One sees this by packing disjoint balls of the margin
radius at the reached supports, decreasing that radius by a fixed
factor. It pays the weight change in Sign (7) above a fixed level.
The only vacuum cost after the root of the filled estimate is per
cell by Volume (5)–(6), now uniformly bounded. For several occupied
cells use (6) of Volume with all other cells empty. Its proof uses
the graded reflected form on the torus and includes odd cell
words, with no condition on the distances between occupied cells
apart from the margins. Thus a possible increase of the starting
period to embed fixed Euclidean positions is unnecessary for
(6) here. The local coordinates, the bounds on the cover and
the number of occupied cells are uniform. This establishes the
estimate for all translated configurations in question.

*Derivatives.* At fixed $i$ the algebra (32) applies by Trace §1.
For either of the odd currents $O$ and an exterior word $W$ use

$$
   -a\sum_\nu t^\nu_{\alpha\dot\alpha}\,
            \omega_i\big(O(\partial_\nu f)W\big)=
     \omega_i\big((\mathsf q_\alpha\bar{\mathsf q}_{\dot\alpha}+
                  \bar{\mathsf q}_{\dot\alpha}\mathsf q_\alpha)
                              O(f)\,W\big).
 \tag{7}
$$

The parentheses specify action on the one label. Use two nested
functions equal to one near that label and zero near $W$, with
disjoint gradient supports as in Algebra §1. The equality is first
one of classes. Both sides have an odd insertion, so its mean is
zero and the connected equality gives (7). The four matrices are
a basis, and the factor $1/a$ is bounded by (3). Iterating inside
the earlier surfaces transfers $K_0$ derivatives to $2K_0$ current
labels for any **fixed** $K_0$. All derivatives of the original
smear are transferred before taking limits.

For a given pair of distinct points let $r$ be their distance
capped at one. Choose $q$ so $a_q$ is comparable to $r$ and
small enough for (6). One can cap $a_q$ by a fixed smaller
number for this choice. In balls of radius $a_q/8$ choose the
nested surfaces for (7) at fixed mutual margins in units $a_q$.
Their gradients are each $a_q^3$ times a normalized profile in
(6). Thus the extra cost of the two currents for one derivative
is $a_q^6 a_q^{-7}=a_q^{-1}$, apart from the arbitrary common
loss in (6).

Take two product mollifiers at level $p\ge q+p_0$, $p_0$ fixed
large enough to stay inside the surfaces. Use the moments in
Sign (11) through order $K_0-1$. On changing $p$ to $p+1$ one
label at a time, each difference is $a_p^{K_0}$ times a sum of
$K_0$th derivatives of normalized profiles. This follows by
integrating the one-coordinate difference $K_0$ times. The
moment zeros give compactly supported primitives. Differentiate
in the centers before using (7), keeping the cutoffs fixed in a
neighborhood. By (6)–(7) the difference for $\partial^\lambda$
is bounded by

$$
 C_\rho a_p^{K_0-|\lambda|}
          a_q^{-K_0-7-\rho}
           L^{(6/5+2\rho)(p-q)} .
 \tag{8}
$$

Fixed adjustments in the level of a ball cost only fixed
constants. For $K_0>|\lambda|+6/5+2\rho$ the differences are
summable. The initial pair of mollifiers has bound
$C_\rho a_q^{-7-|\lambda|-\rho}$. Use $\rho\le\eta$.
As in Sign §3, testing the mollified functions against disjoint
profiles identifies the limit by distributional continuity in
Products, Theorem 2. This proves (5), and also proves continuity
of the sharp-time inner products away from coincident points.

## 3. Reflection at positive times

On the lift $g$ changes sign under a shift by $d$ on any single
axis. It is odd under inversion of all coordinates by the current
spin and vector transformation in Algebra §1, and is conserved
away from the translates of the origin. As in Sign, Lemma 3,
its outward flux through a small surface enclosing the origin is

$$
                         \Phi=-2m_i=2a e_i .
 \tag{9}
$$

Indeed the integral against a gradient with the function one
near zero is $2m_i$ by Algebra (23) and
$\sum_{\alpha,\dot\alpha}\mathsf S_{\alpha\dot\alpha}
 t^4_{\alpha\dot\alpha}=2$. The gradient is inward for a
decreasing radial cutoff. A single lift suffices for this
calculation.

Choose real $\phi\in C_c^\infty(\mathbb R^3)$ supported in the
unit ball, $\int\phi^2=1$. Write $\chi=\phi*\phi(-\,\cdot)$,
$\chi_R(z)=\chi(z/R)$ and for $1\le R\le d/10$ put

$$
               A_R(t)=\int_{\mathbb R^3}\chi_R(z)g_4(t,z)\,dz,
                         \qquad 0<t<d .
$$

Use spatial representatives about zero. The spatial difference
support stays strictly inside the lifted box, including for the
two factors of the convolution. By antiperiodicity in time,
inversion and evenness of $\chi$,

$$
                            A_R(d-t)=A_R(t).
 \tag{10}
$$

For any finite list $0<t_j<d/2$ the matrix with entries
$A_R(t_j+t_k)$ is positive semidefinite. Indeed take the current
$J_{4\alpha}$ on these slices with spatial smear
$R^{-3/2}\phi(\cdot/R)$, sum the reflected inner products over
$\alpha$, and use Energy (21). The minus in the reflection
of the fourth component cancels the inversion sign of $g_4$
on interchanging the spatial variables. The finite-box
reflection is legitimate by Products, Theorem 5 and (5) above.
Both reflected time margins are positive for a fixed list.
In particular $A_R$ is real and nonnegative.

For $j\ge0$ take the $j$th forward difference on each of the
two arguments at $t/2$, and divide by the step to the power
$2j$. This is a quadratic form with coefficients
$(-1)^{j-k}\binom jk$ divided by the step to the power $j$.
It is nonnegative for small steps. By smoothness it tends
to $A_R^{(2j)}(t)$. Symmetry (10) gives
$A_R^{(2j+1)}(d/2)=0$. Since its derivative is nonnegative,
$A_R^{(2j+1)}(t)\le0$ for $0<t\le d/2$. Altogether,

$$
             (-1)^j A_R^{(j)}(t)\ge0
                    \qquad(j\ge0,\ 0<t\le d/2).
 \tag{11}
$$

An infinite-volume semigroup formula is unnecessary on the torus.
The antiperiodic sign is used in (10). A spatially constant
fermionic test on the full torus is never used.

## 4. Controlling the flux across the sides

Work in $1\le t\le d/2$ with the same $R$. In the next integrals
$\mu=1,2,3$ is a spatial component. Put

$$
 h(s)=\int_{\mathbb R^3}\sum_{\mu=1}^3
         g_\mu(s,z)\partial_\mu\chi_R(z)\,dz,\qquad
 h(s)=h_{\rm near}(s)+h_{\rm far}(s)
$$

for $0<s\le d/2$, splitting at $|z|=1$. In the split integrals
and in the flux balance through (16) take **real parts**.
The unsplit integral is real by the derivative identity below,
and $m_i$ is real by (3) and the pressure identity, Denominator
(4). No reality assertion about a separate mixed current
component is needed. The far integral extends
smoothly to zero. The even extensions in $s$ follow by inversion.
Conservation at separated points and integration by parts give
$h=A_R'$. In particular

$$
                (-1)^j h^{(j)}(s)\le 0
                        \qquad(j\ge0,\ 0<s\le d/2).
 \tag{12}
$$

Use the region $|x_4|\le t$ on the lift with
$Z=\{|x_4|\le1,\ |z|\le1\}$ removed. The divergence of
$\chi_R g$ outside the origin is the integrand of $h$.
On $\partial Z$ the flux is $\Phi+O(R^{-2})$ by (5) and
$\chi_R=1+O(R^{-2})$ there. Thus the exact balance of Sign
(16), using continuity at the endpoints, reads

$$
 2A_R(t)-\Phi=
        2\int_0^1 h_{\rm far}(s)\,ds
        +2\int_1^t h(s)\,ds+O(R^{-2}).
 \tag{13}
$$

There is no boundary term from the edge of the lifted spatial box.
The second integral is nonpositive. For any fixed integer $n\ge1$
and small $\rho>0$, (5) and
$|\nabla\chi_R(z)|\le C\min(|z|R^{-2},R^{-1})$ give

$$
 \begin{aligned}
 |h_{\rm near}^{(j)}(s)|
       &\le C_{j,\rho}R^{-2}s^{-3-j-\rho}
               &&(0<s\le1,\ 0\le j<n),\\
 \sup_{[0,1]}|h_{\rm far}^{(n)}|
       &\le C_n R^2 .
 \end{aligned}
 \tag{14}
$$

For the first estimate the radial upper bound is a constant times
$R^{-2}\int_0^1 r^3(s^2+r^2)^{-(7+j+\rho)/2}dr$.
For the second, the support has volume at most $C R^3$ and
is separated from every singularity on the lift.

**Taylor expansion from positive time.** Fix $0<\sigma\le1$.
For $0\le s\le\sigma$ expand **only** $h_{\rm far}$ at $\sigma$
through order $n-1$ and use the second line of (14) for the
remainder. In the Taylor coefficients replace
$h_{\rm far}^{(j)}(\sigma)$ by
$h^{(j)}(\sigma)-h_{\rm near}^{(j)}(\sigma)$. By (12),

$$
                h^{(j)}(\sigma)(s-\sigma)^j\le0
                        \qquad(0\le j<n).
$$

All these terms can be dropped in an upper bound. This gives

$$
 h_{\rm far}(s)
    \le C_{n,\rho}
        \big(R^{-2}\sigma^{-3-\rho}+R^2\sigma^n\big)
                         \qquad(0\le s\le\sigma).
 \tag{15}
$$

The sign of the **whole** integrand $h$ and its derivatives
at one positive time is essential here. No sign of a derivative
of either part is assumed. For $\sigma\le s\le1$ use (12) at
order zero and (14). Integration yields

$$
   \int_0^1h_{\rm far}(s)\,ds
        \le C_{n,\rho}
             \big(R^{-2}\sigma^{-2-\rho}+R^2\sigma^{n+1}\big).
 \tag{16}
$$

Set $\sigma=R^{-4/(n+3)}$. The powers of $R$ are
$-2+(8+4\rho)/(n+3)$ and $-2+8/(n+3)$. Taking $n=2$ recovers
the exponent of Sign. For given $\epsilon>0$, take $n$ large
but fixed so both powers are at most $-2+\epsilon$. Equations
(9), (11) and (13) imply

$$
               0\le A_R(t)\le a e_i+C_\epsilon R^{-2+\epsilon}
                      \qquad(1\le t\le d/2).
 \tag{17}
$$

Take $R=d/10$ and use (3) to obtain the first line of (1).
In particular, the estimate is obtained in the **one-box**
continuum theories, before selecting any infinite-volume state.

## 5. Summing pressure differences

Here we use the further inputs of Vacuum. In particular for the
magnetic torus of the **same** side we use $0\le D_i^P\le D_i$
of Lemma 2, including its comparison of the paired and physical
integrals. We record a detail of the boundary action below.
Use Lemma 3 for the first boxes, Proposition 1, Lemma 5 and the
integrability from Lemma 6. The analytic quotient is strictly
positive, $u_i\ge0$, and $u_i'=4\varkappa_i e_i$ almost everywhere.
On the large boxes one can use the pointwise identity by Denominator
(1) and Vacuum (13). The bounds for $\varkappa_i$ are positive
and uniform. All quantities in (1) are measurable. For example
at fixed displacement the derivative of the limiting ratio
determines the energy with the limiting coupling derivative of
Trace (18). The latter is a pointwise limit of derivatives at
fixed levels. Countably many shifts and levels can be included
in the selection.

Let $k'=kK$ and $B=3^{k'}=L^K$ as in Vacuum §5.
Write $U_i=\sup_l\sup_{I'}u_i^{[l]}$,
$E_i=\sup_l\int_I(e_i^{[l]})^-$. The relation (16a) of Vacuum
is used with its continuous extension through any exceptional
points. By (17) there

$$
                U_i\le B^{-4}(U_{i-k'}+C E_{i-k'})
                         \qquad(i\ge k').
 \tag{18}
$$

The finitely many starting values are uniformly bounded by the
first-box estimate and this recurrence with the uniform integrals
of Vacuum, Lemma 6. No rate for small boxes is required. Set
$\gamma=2-\epsilon$. Above the fixed onset $E_i\le C_\epsilon
3^{-\gamma i}$ by (17). Multiplying (18) by $3^{\gamma i}$ gives
a geometric recursion of ratio $B^{\gamma-4}<1$ on each residue
class. Hence $U_i\le C_\epsilon 3^{-\gamma i}$. On $I'$ now use

$$
 \left|\int_{I'}4\varkappa_i e_i\right|\le U_i,\qquad
 \int_{I'}4\varkappa_i |e_i|
     =\int_{I'}4\varkappa_i e_i+
                  2\int_{I'}4\varkappa_i e_i^- .
$$

This proves the second line of (1). For each rational
$\alpha<2$ choose $\gamma>\max(0,\alpha)$ with $\gamma<2$.
The sum in (2) is integrable by Tonelli's theorem and the
geometric series. Intersect the full-measure sets over these
rational numbers and the shifts $l$. Monotonicity of the weights
then gives (2) for every real $\alpha<2$.

**Boundary action in the same-side inequality.** In using Vacuum
(5)–(7) one needs the unitary action on the **whole** cut-face
vector of Plane §3. To see this explicitly, write $f$ for the
bump in Gauge weight §1. On the bump factor use the unitary
$h(V)\mapsto h(\Omega^{-1}V\Omega)$ on Haar $L^2$. Since $f$ is
central this sends $f(U^{-1}V)$ to
$f((\Omega U\Omega^{-1})^{-1}V)$. On the matrix factor use tensor
powers of conjugation on Hilbert–Schmidt matrices. The two actions
together implement the rotation of the face vector, including
its collar. Use the inverse unitary for the opposite orientation.

For clarity, work in the covering-link coordinates of Vacuum §1.
Fix the two rows of crossing links to identity as in Plane §2.
When a crossing link at the exit from the positive half has value
$U$, its other endpoint is a translate. The gauge change on the
representative negative site is $\Omega^{-1} U\Omega$ for the
convention $U\mapsto g_{\rm start} U g_{\rm end}^{-1}$ and
positive gauge change one. Extend it by the seam conjugations.
Each crossing row can be set separately. A translated identity at
a transverse seam is still identity, so a cut plaquette contains
the two tangential links with one conjugated by $\Omega$. This is
true also at the intersection of the two magnetic seams because
the conjugations commute. No fundamental transition matrix is
absorbed into an individual link here. In the interior the other
seams still run parallel to the time planes, so the reflected
pairing of the half integrals is unchanged. The exit strings
use the orthogonal adjoint action and the relative spin sign
per channel. Thus the boundary pairing is a unitary matrix
element on the same vector with the other seams held fixed.
Its modulus is bounded by the norm square. Repeating one axis
at a time gives the auxiliary inequality used there. The
subsequent transfer (7a)–(7d) of Vacuum is an additional
construction input. A finite-cutoff inequality for the original
half-overlap has not been assumed.

## 6. Consequences

**Four-space estimate.** In any one four-space state under the
hypotheses of Sign, with the notation there, for $R,t\ge1$,

$$
             0\le A_R(t)\le a e+C_\epsilon R^{-2+\epsilon}.
 \tag{19}
$$

In fact the semigroup formula of Sign, Lemma 3(d) gives (11)
for every $t>0$. Fix a strictly earlier positive time to
differentiate the spectral integral, so all energy powers are
damped. Use Sign (10) for (14) and apply (12)–(17) without
a period restriction. No estimates of high derivatives
uniform in their order are needed. At zero energy this gives
a quantitative decay of the normalized **smeared supercurrent**
norm squared. The spatial normalization $R^{-3/2}$ is essential.
Removing it would multiply the bound by $R^3$. Equation (19)
does not prove strong convergence of the unnormalized local
charge on the vacuum.

**Choice of state.** Remove also the exceptional sets of Common
§1 at the same prescribed sequence, including those of the
finite Ward determinant. At each remaining displacement every
sufficiently large period has the denominator bound and the
chosen one-box energies tend to zero. On any further selection
giving the convergences in Application §1 the limiting charge
normalization is nonzero by (3) and the fixed comparisons in
Vacuum, Lemma 7. In that limit $e=0$. Thus one may apply
Application with its other hypotheses on this same set. This
argument imports neither a low-energy threshold nor the
conclusion of Application in proving (1).

The positive part in (1) is controlled in the integral over
couplings. It could still concentrate on shrinking intervals.
An absolute uniform estimate in $\delta$ would require an
additional argument. None of the estimates gives the physical
gap without the other ingredients of the construction and of
Xu's argument.

## Input revisions

All entries refer to blobs at the input commit. Statements from
these papers are used subject to their assumptions.

| Source | Use | Blob |
|---|---|---|
| [Denominator](gap_physical_denominator_dec28.md) | (1)–(2) | d5aeeebabf793fadaf2c328a70f33c931391fe7c |
| [Vacuum](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | (8), (13), (16a)–(21), (24) | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a |
| [Sign](../overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md) | (3)–(13), (16)–(20) | 34a5280c8dd0e809cd45a65cf7f89ff23acee80f |
| [Trace](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) | §1 | 284a9a4bed0cebab61dec2d7a4937ac08386d964 |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | §1, (17), (23), (32) | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Charges](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md) | §1, (9) | 3748d6370edb846beba2f360eb611057151418b2 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | §5 | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Powers](../overlap_adjoint_20261205/overlap_charged_powers_dec25.md) | (3) | 0becea78f48aaa7516c8513f9be4e1d338b00cfa |
| [Short](../overlap_adjoint_20261205/overlap_short_distance_dec25.md) | Theorems 1–2, 4 | d15ad761d9ce7ffdf0b246d21c0c47e56441c27b |
| [Products](../overlap_adjoint_20261205/overlap_composite_products_dec25.md) | Theorems 1, 2 and 5 | cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6 |
| [Volume](../overlap_adjoint_20261205/overlap_antiperiodic_volume_dec25.md) | (4)–(7) | d0b834d5678f515f8feec873a7cf4d8c76e14f85 |
| [Translations](../overlap_adjoint_20261205/overlap_antiperiodic_states_dec25.md) | Theorem 1 | 29703740ecaae04097e2ee4d223ae7b8436f0ae7 |
| [Hierarchy](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) | §4 | d952bce1348f10fc89a440d6ccea41c82a26e0b8 |
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §§1–3 | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |
| [Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §1 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Energy](../overlap_adjoint_20261205/overlap_energy_bounds_dec25.md) | §5, (21) | e5ce1550d18b6510a95680b5c2920a2690c8e831 |
| [Plane](../overlap_adjoint_20261205/overlap_gram_plane_dec25.md) | §§1–3 | c278ff8605df25b6f17d1f8dacf7f1de356e0ef6 |
| [Gauge weight](../overlap_adjoint_20261205/gauge_weight.md) | §§1–2 | b48862a87ad76d1e70707bb647f582671a73238f |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
