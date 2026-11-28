# Complete current-bearing spatial curvature bound

28 November 2026 UTC. Human operator: Li Botao. Joint derivation:
ChatGPT, GPT-6 Astra Pro, `/root` and `/root/acceptance_audit`.
Written by `/root/acceptance_audit`. Original Wilson–Majorana B08.3,
Issue 149, task `cliff40-15`, PR 166. Input commit:
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

The coordinator and acceptance agent independently derived the
potential-energy comparison. The acceptance agent supplies the coarse
all-link ball of radius `1/(8 sqrt(beta))` and the constants below.
The coordinator supplied the complete clover consequence. Both rely on
the separately authored quantitative complete-source theorem and the
joint short-time energy corollary. A distinct whole-proof review is
required; neither contributor independently certifies this result.

## 1. Exact representation and source normalization

Use the original potential-centered transfer throughout the source
inequalities below:

\[
\begin{gathered}
T=M_gKM_g,\qquad M_g=(vF_m^{\rm can})^{1/2},\\
v(U)=\exp\!\left[-\beta\sum_{p\ {\rm spatial}}
\left(1-\tfrac12\operatorname{tr}_2 U_p\right)\right],\\
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta\ge1,\qquad |m|\le1/2592.
\end{gathered}
\tag{1}
\]

There are exactly `3N^3` original spatial links and `3N^3` spatial
plaquettes. The complete physical Hilbert–Schmidt norm retains all
gauge states, all canonical occupations and all four current outputs.
The original source norm is exactly

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2>0.
\tag{2}
\]

The operator norm `||T||_kin` is the norm of the transfer on the full
kinematic gauge–fermion space. No identification with the physical top
eigenvalue is used. The energy and short-time source bounds established
in the separately reviewed suppliers [1–2] give

\[
\frac{\displaystyle\sum_a\left\|
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\le\frac{16}{5}N^3(2240+64\log\beta).
\tag{3}
\]

In fact [2] bounds the sum of this moment and the corresponding moment
on the other side. Only the displayed nonnegative moment is needed here.
The bound (3) is unchanged by the simultaneous polar unitary on every
transfer and current; its use here is in the potential presentation.

## 2. Kinematic normalization from a physical vector

The norm comparison in this paragraph is performed in the exactly
unitarily equivalent kinetic-centered presentation
`K^(1/2) v F_m^can K^(1/2)`. Its full operator norm equals
`||T||_kin`. The gauge-constant vector tensored with the fully occupied
state of all original `6N^3` canonical modes is a unit physical vector.
The complementary-minor density identity gives its pointwise full-Fock
matrix element equal to one. The constant-mode eigenvalue of the full
convolution is `||K||`. Its exact Rayleigh quotient is therefore

\[
\|K\|\int dU\,v(U),
\qquad
\|T\|_{\rm kin}\ge\|K\|\int dU\,v(U).
\tag{4}
\]

Equation (4) is not a claim about the same vector's Rayleigh quotient
in the potential presentation. Only the operator norm is carried
between the two presentations by their exact polar unitary.

For a lower bound on the positive scalar integral in (4), put each
original spatial link in the identity-centered SU(2) ball of geodesic
angle radius `1/(8 sqrt(beta))`. Each plaquette angle is at most
`1/(2 sqrt(beta))`, so

\[
v(U)\ge e^{-3N^3/8}.
\tag{5}
\]

The normalized Haar measure of a ball of angle radius at most one is
at least its radius cubed divided by 24. Thus each ball here has measure
at least `2^(-14) beta^(-3/2)`. All `3N^3` links remain in the integral,
and consequently

\[
\int dU\,v(U)
\ge e^{-3N^3/8}2^{-42N^3}\beta^{-9N^3/2}.
\tag{6}
\]

Combining (4)–(6), with `log 2<=1`, gives

\[
\log\|K\|-\log\|T\|_{\rm kin}
\le43N^3+\frac92N^3\log\beta.
\tag{7}
\]

The ball restriction is used only to bound this positive normalization
integral from below. It places no restriction on the original physical
gauge law or on any current expectation.

## 3. Complete source-bearing potential energy

Return to the original potential-centered transfer. Its full positive
ordering and the uniform complete density bound in [1] imply

\[
T=M_gKM_g
\le\|K\|\,vF_m^{\rm can}
\le\|K\|e^{40N^3}vI.
\tag{8}
\]

The logarithm is operator monotone. Its resolvent representation and
positive regularization justify the quadratic-form limit for the
injective transfer. Since `v` is scalar multiplication, (8) gives

\[
\begin{aligned}
\beta\sum_{p\ {\rm spatial}}
\left(1-\tfrac12\operatorname{tr}_2U_p\right)
&\le -\log\frac{T}{\|T\|_{\rm kin}}\\
&\quad+
\left[40N^3+\log\|K\|-\log\|T\|_{\rm kin}\right]I.
\end{aligned}
\tag{9}
\]

Apply (9) to every complete column in (2), then use (3) and (7).
The actual normalized source-bearing sum satisfies

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[\sum_{p\ {\rm spatial}}
\left(1-\tfrac12\operatorname{tr}_2U_p\right)\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le\frac{N^3}{\beta}
\left[7251+\frac{2093}{10}\log\beta\right].
\end{aligned}}
\tag{10}
\]

The constants are the exact sums

\[
\frac{16}{5}\,2240+40+43=7251,
\qquad
\frac{16}{5}\,64+\frac92=\frac{2093}{10}.
\tag{11}
\]

The positive density obtained by summing the four columns times their
adjoints is invariant under spatial translations and proper cubic
rotations. This is the full spatially summed current and the complete
spinor norm; it is not an invariance statement for a selected row.
All `3N^3` plaquette expectations in (10) are therefore equal. For
each original spatial plaquette,

\[
\boxed{
\frac{\displaystyle\sum_a\left\|
\left(1-\tfrac12\operatorname{tr}_2U_p\right)^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le\frac{2417+\frac{2093}{30}\log\beta}{\beta}.}
\tag{12}
\]

This is an expectation in the displayed positive cut-source density.
In particular, no assertion about a rough-field event at arbitrary
positions in the original gauge history follows merely from (12).
The definition remains the same at odd admitted periods, with the
original positive fractional transfer powers written in (2).

## 4. Original plaquette and complete clover multipliers

For SU(2), the complete matrix identity is

\[
(U_p-I_2)^\dagger(U_p-I_2)
=2\left(1-\tfrac12\operatorname{tr}_2U_p\right)I_2.
\tag{13}
\]

Each original clover matrix is the sum of its four oriented
plaquette-minus-inverse matrices divided by eight. Matrix
Cauchy–Schwarz for this full sum, followed by the SU(2) identity for
each summand, gives

\[
\begin{aligned}
F_{ij}^{\dagger}F_{ij}
&\le\frac1{16}\sum_{p\ {\rm in\ the\ four\ leaves}}
(U_p-U_p^\dagger)^\dagger(U_p-U_p^\dagger)\\
&\le\frac12\sum_{p\ {\rm in\ the\ four\ leaves}}
\left(1-\tfrac12\operatorname{tr}_2U_p\right)I_2.
\end{aligned}
\tag{14}
\]

Every clover leaf and its original based parallel transport is
retained. The scalar plaquette traces in (14) are the original traces
at their translated positions; reversing a plaquette does not change
that scalar.

Tensor the complete column in (2) with `I_2` solely to carry the original
fundamental matrix multiplier. Its squared norm is twice the original
one. Equations (12)–(14) prove both bounds

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
(U_p-I_2)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\qquad\le\frac{2}{\beta}
\left[2417+\frac{2093}{30}\log\beta\right],\\[3pt]
&\frac{\displaystyle\sum_a\left\|
F_{ij}
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\qquad\le\frac{2}{\beta}
\left[2417+\frac{2093}{30}\log\beta\right].
\end{aligned}}
\tag{15}
\]

Only the output of the fundamental multiplication need be charged;
its norm is taken on the full original gauge-function space, with
every physical input state retained. No physical or spinor source is
replaced by that auxiliary matrix index.

On every fixed allowed running family, the common right side of (15)
is exactly

\[
\frac{K_0}{2\log N}
\left[2417+\frac{2093}{30}
\log\!\left(\frac{4\log N}{K_0}\right)\right]
\longrightarrow0,
\qquad \beta_N=\frac{4\log N}{K_0},
\tag{16}
\]

once `beta_N>=1`. The constants are uniform on the entire original
mass cap. This conclusion does not select tuned masses on that family.

## 5. Acceptance scope

The estimate controls the actual original spatial plaquette and clover
multipliers acting at the specified positive current cut. It may be
used for a complete term that has genuinely been brought to that
operator order. It does not commute these factors through arbitrary
transfer powers, differentiate a polar unitary, compare a different
current source with the original source, or remove any Wilson,
force, product-rule, Bianchi or cubic Ward contribution.

No integrated Ward numerator sign, regular tuned mass, or original
scaled residual is proved by this curvature estimate. The criteria
and score remain unchanged: `2021/50=40.42`.

## Sources

1. `../integrated/complete_current_short_time_lower_bound.md`, equations
   (1)–(6), (19)–(21): complete physical current lower bound, inverse
   forms, full density bounds and kinematic normalization.
2. `complete_unpadded_source_energy.md`, equation (7): complete actual
   long-time transfer-energy bound and the exact coefficient `16/5`.
3. `../current/local_haar_current_transport.md`, section 4: complete
   spatial source symmetry and treatment of fundamental matrix outputs.
4. The original canonical source, current and density files pinned in
   those proofs remain the immutable physical inputs.
