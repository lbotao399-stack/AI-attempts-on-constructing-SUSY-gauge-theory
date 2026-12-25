# Unmodified elementary words on the very same expanding thermal sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [saturation (1)–(4)](overlap_mixed_saturation_dec25.md)
through **01ce475127665a53deca471766e5193543de0287**
and the [D02 allocation](../../milestones/physical_suppliers_1_8.md).
Here we check compatibility with D02.1 directly
on the unmodified family. No passage from a
positive valence mass is used.

## 1. One diagonal and its estimates

Keep the target of [target (2)](overlap_division_target_dec24.md)
and the infinite subsequence of period exponents
$i_l$ there with bounded deficit. Let $d_l=3^{i_l}$.
Take one increasing sequence of depths $N_l$ from
[family §1](overlap_mixed_family_dec25.md) with
$N_l>l$, large enough at each $d_l$ for
[profiles (1)](overlap_division_profiles_dec24.md),
[Fourier (1)–(2)](overlap_division_fourier_dec25.md)
and [moments §1](overlap_spectrum_moments_dec25.md).
Include the first $l$ fixed periods too. At any
one period each such finite set of conditions holds
eventually. Keep also the logarithmic fit of
[running (4)](overlap_occupied_running_dec24.md)
and [trajectory (8)–(9)](overlap_occupied_trajectory_dec24.md),
requiring the error in the first limit below to
be less than $1/l$ at the chosen period and
$\log d_l\le\log(1/a_{N_l})/l$. Thus
$$
 \lim_{l\to\infty}\frac{\beta_{\rm bare}}{\log(1/a_{N_l})}
 =\lim_{l\to\infty}\frac{\beta_{\rm bare}}{\log(d_l/a_{N_l})}
 =\frac3{\pi^2},\qquad m_{\rm bare}=0.                              \tag{1}
$$
The fixed-period conclusions still hold on this
subsequence. Use the **original** normalized
vacuum on each expanding box, periodic in space
and antiperiodic in spin time.

Take compact physical supports with the common
origin and lower corners of
[frames §1](overlap_thermal_rows_frames_dec23.md).
Work on a lift containing the supports and all
cells meeting them. For large $l$ this lift is
inside a box with seam outside. For instance,
integer translates by the period preserve every
grid of fixed width eventually. Use the spin
transition on such translates. Moving the seam
in this description is the change of variables
by site signs on the spin fields, with determinant
one at each site. The Wilson kernel is conjugated,
as are its sign and the overlap operator. All
signed transports keep their endpoints. Thus the
argument uses exactly the fixed blocking origin,
including on both sides of zero.

Use any fixed number of both chiralities of
equation and ordinary rows in (1) of family at
fixed positive widths and the smooth bare fine
tests $h=1$. Allow all their independently
chosen fixed paths in the measured grids,
including any bounded Borel function of any
finite list of terminal path products and
all repeated, reversed and overlapping uses.
The graph is declared in physical units with
the common ternary subdivision. Use (3)–(4) of
family, restricting each compact test to the
actual cells used. The counts in (4) for a
box of side $D$ can be replaced by
$12(2+D/u)^4$ at width $u$. A bounded physical
profile in that box has first squared cost in
family (3) bounded by $(D+2u)^4$ times the
squared supremum at a single width, including
$u=a$. The second costs the additional $u$.
Keep the full original noise matrix and the
equation self subtraction.

Let $W_0$ be the list of measured products,
adjoining the required tree connectors. Use
$Z_{\rm c}$ in [joint (2)](overlap_division_joint_dec24.md)
and the complete elementary polynomial $Z$
there. At each ordered subset of $b$ unit tags,
the variation bound on the pushforward of
$Z\,d\mu/\mathcal Z$ to the path arguments is
at most
$$
                         C_1\,\max(1,b)^b .                         \tag{2}
$$
Here and below an absolute enlargement of $C_1$
is allowed. Indeed give each tag radius $1/b$
when $b>0$ in joint (3). The error of replacing
$Z$ by $p_0 Z_{\rm c}$ has bound
$C_1 b^b a^{2\varepsilon}$,
$\varepsilon=10^{-9}$, **before** the gauge
projection. These constants are independent
of $l$ after the onsets. No growing factor
of (5) of family is used. For the reference
term the empty bra gives precisely the
original unmarked probability. For these
trees $\widehat Z=Z_{\rm c}$.

In particular use [angles (1)](overlap_spectrum_angles_dec25.md)
with empty marks, no gauge averages and no
additional polygon. The current and pair factor
is identically one, so its matching error is
zero. Equivalently apply [forest (3)](overlap_division_forest_dec25.md)
to the unmarked probability and the fine Haar
measure on the first grid with $ah\ge x_N^{-3}$.
On that grid Fourier (6) and subdivision give
a variation error at most
$$
           C\,4(d_l x_N^3)^4 K'_t x_N^{-30}
$$
for the vacuum. Indeed the positive edges are
bond-disjoint, have length at least $h_*$,
and one uses the empty coordinate throughout.
After multiplication by the forest polynomial,
the summed error increases by at most $A_1$
by the invariant variation in forest (3).
This tends to zero by the onsets, increasing
them to require $d_l^4 K'_t\le x_N^{1/1000}$.
Every fixed graph used here is coarser eventually.
The resulting limit is therefore exactly the
ordered contact measure of family (2) on these
compact observations with **no** auxiliary factor
other than one.

For clarity, the fixed positive tree products
reduce to ordered products of the independent
Haar increments on the common finest fixed grid.
No small error is multiplied by the number of
times a path reads a link. Projection uses the
group word on the whole observation. In the
shrinking-width argument of
[limits §3](overlap_spectrum_limits_dec25.md)
replace the count $(d_l/u)^4$ of smaller cells
by $(2+D/u)^4$ for each compact test. Thus
the unequal-corner squared cost is at most
$C(D+2u)^4u^4$. Only the support enlargement
by the **fixed** cells is needed. The equal
corner and Riemann errors are the compact-box
bounds of limits §§2–3. This proves the contact
limit on every fixed list, including $h=1$
against a fixed width. It also permits any
fixed finite list of shrinking tests with
the specified limiting ratios. Use family §3
for square-summable deterministic width
superpositions on bounded physical widths
and smooth joint tests, now with (2) on fixed
compact charts. The Fourier seminorm
$C^{10b+2}$ and the summable tail there have
constants independent of the surrounding period.
These estimates include all coincidences and
every fixed source degree on one sequence.

## 2. Determinants and ordinary surplus

For $h=1$ throughout there is no birth and the
coefficient at $k$ equation and $k$ ordinary
labels in that order is
$$
     (-1)^{k(k-1)/2}
       \det\left[\int f_i(X)^T C^{-1}f_{j'}(X)\,d^4X\right]_{i,j'=1}^k
                                                                    \tag{3}
$$
in **source** order. This is the expansion of
the mixed exponential, moving all ordinary
sources past the later equation variables.
For field order multiply by $(-1)^k$. To see
nonvanishing at any $k$, take nonzero real
smooth functions on disjoint balls and in each
ball use that same function on both slots,
with one fixed color and the two ordered spin
partners of either chirality $\sigma$. Then
$C_\sigma^{-1}=\sigma J$, so the determinant
is the product of $\sigma$ times the positive
integrals of the squared functions, one factor
per ball. At a common fixed positive width the
same calculation holds on distinct cells with
the physical cell volumes and the identity
transport between identical roots.

If at $h=1$ the counts are unequal, the comparison
has zero coefficient. The undivided variation
bound is $C_1 b^b a^{2\varepsilon}$ at every
such degree, including any ordinary surplus
greater than two and all four saturating rows.
For two separated groups each of odd total
elementary degree take fixed transported
blocks with disjoint fine supports, including
the supports of their shared birth columns.
There is no cross entry of $M$ or $N$ of joint
(2). Each remaining exponential uses only even
degrees within its group. The reference term
therefore vanishes and the very same error
bound applies. For arbitrary overlaps the
answer is the common ordered exponential and
Haar evaluation already proved. In particular
the noise at positive widths cannot be dropped
in treating ordinary excess. This proves the
unmodified alternative at the degrees and on
the gauges of D02.1 within the common fit.

The full fixed-period statements are family
(2)–(5) and saturation §§1–3. This argument
does not transport the growing-volume bound
(2) to the extra open ket or renormalized
local insertions. Their simultaneous four-space
limit, additional local composites, spectral
cuts and adjoint identities are different
obligations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
