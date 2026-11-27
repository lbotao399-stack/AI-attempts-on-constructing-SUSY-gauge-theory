# A uniform second-order mass bound for the complete clover-current family

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/physical_current`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08/C14.
Input: `c8445b5a2f305f4a6599b312748db00fc878ce47`, PR 166.
The root coordinator read the live Issue and its eight comments before
delegation. Its existing human ownership is retained.

This is a new uniform estimate on the original compact domain. It does
not locate the tuned masses or remove the negative-mass partition loss.
All matrices below act on the original full field space. No physical
mode, source coefficient, clover leaf, or thermal sign is removed.

## 1. Existing conventions and statement

Use the original full Wilson matrix `D_W(m)`, charge matrix `C`,
zero-mass Hermitian kinetic matrix `K`, current `S_mu(x)` and ordered
source polynomial `P_m(U)` from the immutable sources listed below.
The eigenvalues of `K` are counted increasingly with every spinor
multiplicity. In particular, `lambda_5(K)` is its fifth eigenvalue.
Since the kinetic transport acts identically on all four spinors,
this equals the second eigenvalue of its real color-and-site matrix.

Let `q >= 1` be the number of original local currents whose complete
four-spinor outputs are retained; sites and current directions may
repeat. The complete row matrix of these `q` currents is `F`.
No source subset of its `4q` original tags is omitted. At every
compact field on a period-`N` lattice, `N >= 3`,

\[
\boxed{F^\dagger F\le144qI,\qquad
F^\dagger F\le2304qN^5\lambda_5(K)I.}
\tag{1}
\]

The second inequality is consistent with the physical corank-four
counterexample: there `lambda_5(K)>0`. It also quantifies the vanishing
of every original clover when the complete kernel has dimension eight.

At positive bare mass, the original vacuum coefficient
`w_m(U)=P_{m,empty}(U)` is positive. With the same complete exterior norm
`||P_m(U)||_t^2=sum_I t^{|I|}|P_{m,I}(U)|^2`,

\[
\boxed{
\frac{\|P_m(U)\|_t}{w_m(U)}
\le
\left(1+\frac{144qt}{m}\right)^2
\left(1+2304qN^5t\right)^{2q-2},
\qquad m>0,\quad t\ge0.}
\tag{2}
\]

This holds uniformly over **every** original compact gauge field.
Thus the existing field-dependent second-order mass pole has an
explicit field-independent constant, even for arbitrarily many
currents. The finite number `q` is not required to remain fixed as
the cutoff changes; its full dependence is displayed.

At theta zero, integrating with the original Wilson gauge weight and
dividing by the original physical partition gives exactly the same
bound:

\[
\boxed{
\frac{\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}
 {Z_N(m,\beta,0)}
\le
\left(1+\frac{144qt}{m}\right)^2
\left(1+2304qN^5t\right)^{2q-2}.}
\tag{3}
\]

It holds for every positive coupling and `m>0`, within the original
source and partition conventions. The physical-source rescaling is
retained by replacing each current row with its specified multiple;
section 6 gives the corresponding exact weighted constant.

## 2. Two low color fields control every original plaquette

For this proof only, take two orthonormal real color-and-site
eigenfields of the complete kinetic matrix. Their eigenvalues are
the first and second color eigenvalues. Their real span has unit
vectors `u` with

\[
\sum_x|u(x)|^2=1,\qquad
\frac12\sum_{e}|T_eu-u|_e^2\le\lambda_5(K).
\tag{4}
\]

The sum runs over all original positive-oriented lattice edges;
an edge norm compares its two endpoints with the original adjoint
transport and seam sign. This notation is the edge form of the
already used identity `K=(1/2)sum_mu(T_mu-I)^dagger(T_mu-I)`.
Real eigenfields exist because this complete matrix is real symmetric.

Two vertices of the periodic four-dimensional lattice can be joined
by at most `4 floor(N/2) <= 2N` edges. Telescoping the actual orthogonal
transports on such a path and applying Cauchy–Schwarz gives

\[
\bigl||u(x)|-|u(y)|\bigr|
\le2\sqrt{N\lambda_5(K)}.
\tag{5}
\]

Every unit `u` has a vertex with norm at least `N^{-2}`. Hence if

\[
\lambda_5(K)\le\frac1{16N^5},
\tag{6}
\]

the two eigenfields, evaluated at any vertex and placed as the two
columns of their three-by-two value matrix, have smallest singular
value at least `1/(2N^2)`. Indeed (5) proves that lower norm bound
for every real unit combination of the columns. Complex combinations
obey the same singular-value bound because the matrix is real.

For any original plaquette based at that vertex, telescope its four
actual edge transports. Its adjoint holonomy obeys, for each of the
two fields,

\[
|({\rm Ad}(U_p)-I)u(x)|^2
\le4\sum_{e\in p}|T_eu-u|_e^2
\le8\lambda_5(K).
\tag{7}
\]

All four edges are distinct for `N>=3`; repeated orientation would in
any case be counted with its actual multiplicity. The thermal signs
cancel around the contractible plaquette. Summing (7) for both columns
gives an upper bound `16 lambda_5(K)`.

The two nonzero singular values of `Ad(U_p)-I` are both

\[
2\sqrt{1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2}.
\tag{8}
\]

For any three-by-two matrix with smallest singular value at least
`1/(2N^2)`, the sum of the squared norms after multiplication by
`Ad(U_p)-I` is at least

\[
\frac1{N^4}
\left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right].
\tag{9}
\]

To see (9), first orthonormalize the two columns by an invertible
two-by-two change of their test-vector coordinates. For an orthonormal
pair, the sum in question is at least the square of either nonzero
singular value in (8): a two-dimensional span can contain at most one
null direction. Restoring the positive column Gram costs at most
`4N^4`. This changes neither the physical field space nor its operator.

Combining (7)–(9) proves the stronger bound with `16N^4` when (6)
holds. If (6) fails, the expression in square brackets is at most
one. In both cases,

\[
\boxed{
1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2
\le16N^5\lambda_5(K),
\quad\text{every original plaquette }p.}
\tag{10}
\]

This measures distance from either central element. It is not a
restriction to near-identity or smooth gauge fields.

## 3. All clover leaves and the full spinor current

Use exactly `T_a=-i sigma_a/2`. If an original fundamental plaquette
is written as a scalar multiple of the identity plus its traceless
anti-Hermitian part, the squared norm of the three real coefficients
in that latter Pauli part is the left side of (10).
The original four-leaf formula

\[
F_{\rho\sigma}(x)=\frac18
\sum_{p\in\mathrm{clover}_{\rho\sigma}(x)}(U_p-U_p^{-1})
\tag{11}
\]

therefore gives, with its original three real generator coefficients,

\[
\sum_a|F_{\rho\sigma}^a(x)|^2
\le
\sum_{p\in\mathrm{clover}_{\rho\sigma}(x)}
\left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right]
\le64N^5\lambda_5(K).
\tag{12}
\]

The first inequality is Cauchy–Schwarz on the **four retained leaves**;
the factor follows from the original one-eighth and `T_a` normalization.
The same calculation also gives the unconditional bound
`sum_a|F_{rho sigma}^a|^2 <= 4`.

The unordered-plane version of the original current is

\[
S_\mu(x)=\sum_{\rho<\sigma,a}
F_{\rho\sigma}^a(x)\gamma^{\rho\sigma}\gamma_\mu\lambda^a(x).
\tag{13}
\]

Each complete spinor matrix `gamma^{rho sigma} gamma_mu` is unitary.
Cauchy–Schwarz across the six original planes yields

\[
\begin{aligned}
|S_\mu(x)|^2
&\le6\sum_{\rho<\sigma,a}|F_{\rho\sigma}^a(x)|^2
             \sum_a|\lambda^a(x)|^2\\
&\le2304N^5\lambda_5(K)\sum_a|\lambda^a(x)|^2,\\
|S_\mu(x)|^2&\le144\sum_a|\lambda^a(x)|^2.
\end{aligned}
\tag{14}
\]

These are inequalities for the full four-spinor current. Summing the
norm squares of the `q` retained rows proves (1). All sites elsewhere
in the original fermion field remain; the identity in (1) acts on
that entire space.

## 4. Full determinant comparison and uniform mass order

The imported exact source theorem gives, at `m>0`,

\[
\frac{\|P_m(U)\|_t}{w_m(U)}
\le
\frac{\operatorname{Pf}[C(D_W(m)+tF^\dagger F)]}
     {\operatorname{Pf}[CD_W(m)]}.
\tag{15}
\]

Every complete local current obeys the source compatibility relations.
For an original `S_mu` row these use output charge `-C` and output
chirality `-gamma_5`: the real color coefficients and the complete
Clifford matrix in (13) give
`overline F C=(-C)F` and `F gamma_5=(-gamma_5)F`.
Stacking all rows preserves compatibility, with the corresponding
full block-diagonal output matrices. This is only an external tag
organization; there is no change of the physical action.

For a full matrix with positive Hermitian part, the Hermitian part of
its inverse is bounded above by the inverse of its Hermitian part.
Conjugation by the latter's square root reduces this fact to
`Re(I+A)^{-1}=(I-A^2)^{-1} <= I` for anti-Hermitian `A`.
Applying this identity along the complete positive source interpolation
and integrating the logarithmic Pfaffian derivative gives

\[
\frac{\operatorname{Pf}[C(D_W(m)+tF^\dagger F)]}
     {\operatorname{Pf}[CD_W(m)]}
\le
\left[
\frac{\det(K+mI+tF^\dagger F)}{\det(K+mI)}
\right]^{1/2}.
\tag{16}
\]

The orientation is positive throughout by accretivity and the original
charge relation. No inverse at zero mass is used. No commutation of
`F^dagger F` with `K` is assumed.

The full positive matrix
`(K+mI)^{-1/2} F^dagger F (K+mI)^{-1/2}` has rank at most `4q`.
Its four largest eigenvalues are at most `144q/m`, by the first
inequality in (1). All its other eigenvalues are at most `2304qN^5`:
the second inequality in (1), full-matrix eigenvalue monotonicity,
and the definition of `lambda_5(K)` give

\[
\frac{2304qN^5\lambda_5(K)}{\lambda_j(K)+m}
\le2304qN^5,
\qquad j\ge5.
\tag{17}
\]

Here the reciprocal eigenvalues are ordered in the opposite order,
as required by the full-matrix eigenvalue comparison. Multiplying
all `4q` upper factors (padding only by factors at least one when
the actual rank is smaller) in (16) proves (2). There is no deletion
of a small eigenvalue. Integrating the pointwise inequality
`||P_m(U)||_t <= bound * w_m(U)` proves (3) because `w_m(U)>0`.

The original complete-kernel construction in the input attains

\[
\lim_{m\to0}m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
=\frac{4096}{625N^8},\qquad |I|=4.
\tag{18}
\]

Consequently the order two in (2) cannot be replaced uniformly by
order one. The coefficients in (2) are explicit upper constants;
they are not asserted sharp.

## 5. Negative masses keep the original signed partition

The previously proved complete reflected-mass source theorem and
original-normalized partition comparison give, for `-1<m<0`,

\[
\boxed{
\begin{aligned}
&\frac{\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}
 {Z_N(m,\beta,0)}\\
&\le
\left(\frac{1+|m|}{1+m}\right)^{6N^4}
\left(1+\frac{144qt}{|m|}\right)^2
\left(1+2304qN^5t\right)^{2q-2}.
\end{aligned}}
\tag{19}
\]

The proof applies (16)–(17) at the reflected positive mass inside
the pointwise source majorant, integrates that original positive-mass
Pfaffian, and then uses the already proved bound for
`Z_N(|m|,beta,0)/Z_N(m,beta,0)`. The final denominator in (19) is
the original signed physical denominator at `m`.

There is no uniform pointwise division by the original negative-mass
Pfaffian: it can have kernels at nonzero negative mass. Formula (19)
neither removes the displayed volume loss nor places an actual tuned
mass inside a controlled tube. Those remain the B08 obstacles.

## 6. Fixed weights, smearings, and the remaining source rows

For mass-independent real multiples of the local currents, replace
`q` in the two constants `144q` and `2304qN^5` by the sum of the
squares of those multiples. Keep `q` in the exponent because it
counts four-spinor output groups. In particular the physical fine
current multiple `a^{-7/2}/g` gives the exact factor `a^{-7}g^{-2}`
in each Gram constant. General prescribed real linear smearings have
the same statement with the sum, over output groups, of the squares
of their absolute-coefficient sums. This follows from the norm
triangle inequality applied to (14). No physical rescaling is hidden.

Additional original compatible source rows can all be retained at
the same time. Denote their full row matrix by `F_raw`, their total
number of output tags by `r`, and their nonnegative source probe
by `s`. These symbols describe existing additional rows; no row is
discarded. The complete mixed exterior norm is the sum over **all**
current and other source subsets, with weights `t` and `s` respectively.
The exact counterpart of (15)–(16) is

\[
\frac{\|P_m(U)\|_{t,s}}{w_m(U)}
\le
\left[
\frac{\det(K+mI+tF^\dagger F+sF_{\rm raw}^\dagger F_{\rm raw})}
     {\det(K+mI)}
\right]^{1/2}.
\tag{20}
\]

If the additional source Gram is bounded by `bI` on the compact
domain, monotonicity of the inverse after adding the positive current
Gram and the determinant identity give the fully explicit bound

\[
\boxed{
\frac{\|P_m(U)\|_{t,s}}{w_m(U)}
\le
\left(1+\frac{144qt}{m}\right)^2
\left(1+2304qN^5t\right)^{2q-2}
\left(1+\frac{sb}{m}\right)^{r/2}.}
\tag{21}
\]

It holds with every `s>0`, every original additional tag, and all mixed
coefficients. It is not an improved mass-order claim for arbitrary raw
sources; those can saturate the full eight-dimensional kernel. The
original physical integral version and its negative-mass version
follow as above, with the same original partition loss. A bounded
gauge spectator multiplies the right side by its actual supremum.

## 7. Only two local inverse moments for any number of complete currents

There is a stronger integrated consequence that remains finite at
`m=0`. Now require `3|N`, as in the original B08 period family.
Use the original full-law conditional density constant and three-cube
constants from the local inverse-moment proof:

\[
M(g)=\frac{e\pi^2 4^{27}49^6}{32}
       \left(1+\frac{48\sqrt3}{g^2}\right)^3,
\qquad p_3=135,\quad E_3=216,\quad1024\,3^6=746496.
\tag{22}
\]

Every constant retains its supplier's meaning: `p_3` is the available
inverse-moment exponent, and `E_3` is the count of internal links in
the auxiliary `3^4` cube used only for a form inequality. The original
physical measure is not a product measure on these cubes.

The largest four eigenvalues in section 4 can also be bounded by
`||F K^{-1}F^dagger||`, wherever the full kinetic matrix is invertible.
This follows from `(K+mI)^{-1} <= K^{-1}`, while the bound on every
other eigenvalue remains `2304qN^5`. The original conditional-density
proof establishes full-law moments of the upper bound

\[
\|F K^{-1}F^\dagger\|
\le\sum_{\rm cubes}\frac{b_{\rm cube}}{\lambda_3({\rm cube})},
\qquad\sum_{\rm cubes}b_{\rm cube}\le144q.
\tag{23}
\]

Here `lambda_3(cube)` is the supplier's **lowest eigenvalue of the
side-three auxiliary cube form**, not the third eigenvalue of the
full kinetic matrix. This explicit argument prevents confusing the
supplier's side-length subscript with the eigenvalue index in (1).
Each current has fermion support at its own site even when its gauge
clover uses neighboring links. Equation (14) therefore gives the
budget in (23) with all gauge dependence and all current sites retained.

The supplier's convexity calculation gives, for `j=1,2`,

\[
\mathbb E_{\mu_m}\|F K^{-1}F^\dagger\|^j
\le M(g)^{216}\frac{135}{135-j}(746496\cdot144q)^j,
\qquad m\ge0.
\tag{24}
\]

For clarity, its printed conclusion is also stated for
`F D_W(m)^{-1}F^dagger`; the actual proof bounds the stronger full
kinetic expression on the left of (24). It uses (23) and the original
full-law conditional density, so no additional ensemble assumption is
needed. Full kinetic invertibility holds almost everywhere by those
same local inverse-moment bounds.

In the complete determinant product, only the first four factors
need this random bound. Thus integration needs the square
`(1+t||F K^{-1}F^dagger||)^2` and its two moments, independently of
the number `q`. Equations (15)–(17) and (24) prove

\[
\boxed{
\begin{aligned}
&\frac{\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}
 {Z_N(m,\beta,0)}\\
&\le(1+2304qN^5t)^{2q-2}
\left[1+M(g)^{216}\left\{
 \frac{270}{134}(746496\cdot144q)t
 +\frac{135}{133}(746496\cdot144q)^2t^2
\right\}\right],\qquad m\ge0.
\end{aligned}}
\tag{25}
\]

The assertion at `m=0` also follows directly by continuity of the
complete finite source polynomial and the original strictly positive
thermal partition. No coefficient is defined by division at a
background kernel. Formula (25) is uniform over nonnegative mass.
It replaces the old requirement `135>2q` by the fixed requirement
`135>2`, retaining every one of the `4q` current tags.
The displayed `N^5` price remains and is not a cutoff-uniform bound.

At `-1<m<0`, the same right side, multiplied by exactly
`((1+|m|)/(1+m))^{6N^4}`, bounds the original signed-normalized
source integral. This follows by the same reflected-mass comparison
as in section 5. No negative-mass partition estimate is improved.

The entire additional physical source family can remain in this
mass-uniform statement. In the notation of section 6, let `L>=2`
divide `N` and satisfy

\[
p_L=L^3(3L-4)>2+r/2.
\tag{26}
\]

Use the supplier's complete weighted source budget

\[
B_F=\sum_{\rm cubes}
       (t b_{{\rm current},{\rm cube}}+s b_{{\rm raw},{\rm cube}}).
\tag{27}
\]

The separate deterministic cube bounds apply to the full current
rows and the full additional rows. All mixed source coefficients are
kept. The positive determinant factorization behind (21) gives the
full bound

\[
\boxed{
\begin{aligned}
&\frac{\int e^{-\beta S_W/4}\|P_m(U)\|_{t,s}\,dU}
 {Z_N(m,\beta,0)}\\
&\le(1+2304qN^5t)^{2q-2}
\left[1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{2+r/2}
 \binom{2+r/2}{j}(1024L^6 B_F)^j\frac{p_L}{p_L-j}
\right],\qquad m\ge0.
\end{aligned}}
\tag{28}
\]

The source compatibility requires an even output count `r`. To verify
(28), bound both `t||F K^{-1}F^dagger||` and
`s||F_raw K^{-1}F_raw^dagger||` by their sum of weighted cube inverse
eigenvalues. The current product contributes power two, the other
rows power `r/2`; expand the full power `2+r/2`, and apply the
supplier's convexity and conditional-density moments term by term.
This explains every term in (28) without independence of cubes.
The current contribution to the required inverse-moment order is
two regardless of `q`; the additional physical rows retain their
full `r/2` contribution. At negative mass the original reflected
partition loss again multiplies this entire bound.

## 8. Scope, verification and immutable inputs

The new analytic content is the uniform geometric estimate (10), its
full-current consequence (1), the resulting uniform second-order
complete-current source bounds, and the reduction to only two local
inverse moments in (25). Equations (20)–(21) and (28) make explicit
how the unchanged additional physical source hierarchy remains present.

This packet proves no Ward-mass zero, physical Ward residual, actual
tuned-domain inclusion, compatible interacting trajectory, conditional
coarse-field supremum, cutoff-uniform physical current bound, or
general-theta signed normalization. In particular the constants in
(2) grow with `N` and the negative-mass loss in (19) remains.
The score is not changed by these bounded results.

The separate finite verifier tests exact path/rotation/current
normalizations, charge compatibility, noncommuting full determinant
comparison, and every source subset in its declared auxiliary finite
fixtures. The all-field and all-period theorem is the analytic proof
above, not a consequence of finite sampling. Review attribution and
executed counts belong in the corresponding receipts.

Immutable inputs at the stated input revision, unless a more specific
science pin is given:

- `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`:
  the original Wilson action, thermal signs, all four clover leaves,
  all spinor current outputs and physical normalization.
- `n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md`:
  equations (2)–(5), the complete compatible source norm and real-probe
  comparison; published science `7861bf9c3efaf31afcb26b9bf53aa888809d4e59`.
- `n1/research/cliff40_20261126/15/b08_numerator_conditioning/sources/reflected_mass_full_sources.md`:
  the original reflected-mass partition ratio; published science
  `f8a66b7bac4860f046683220c4a23f2fb3bf5db2`.
- `n1/research/cliff40_20261126/15/b08_kinetic_normalization/physical_ward/clover_current_kernel_obstruction.md`:
  the full original configuration attaining (18), and the distinction
  between the two possible nontrivial kernel dimensions; published
  science `f40e1a042583e055d7984f66e99c9099a55288df`.
- `n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md`:
  sections 1–3, the original positive-law conditional densities,
  local inverse moments, and the stronger full kinetic comparison
  used in (23)–(28).

No Lean declaration, formal verification, or external human review is
claimed. Distinct internal AI review is required before publication.
