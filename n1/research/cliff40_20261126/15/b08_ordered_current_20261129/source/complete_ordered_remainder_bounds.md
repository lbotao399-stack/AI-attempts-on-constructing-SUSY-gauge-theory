# Complete ordered electric remainder and its exact thermal cost

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ordered_source`.
Task `cliff40-15`, Issue 149, PR 166. Immutable scientific input:
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

The full source remains between the score and Haar derivative. The
calculation below bounds that native ordered word, all four original
orders, and the entire symmetric density remainder. It uses the sharp
half-source theorem already proved in [1, equation (17)] and the
two-sided Haar identity already proved in [2, equations (7)--(10)].
The additional result is their quantitative assembly with the retained
transfer moment theorem [3]. The resulting absolute thermal bound
still contains an explicit ratio to the original complete current.
That ratio is not estimated here.

Keep the original kinetic transfer, complete canonical source map,
signed mass interval and physical time:

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},\qquad
|m|\le\frac1{2592},\qquad \beta\ge4,\qquad
t=N/3,\quad 3\mid N,\quad N\ge36.
\tag{1}
\]

The symbols `e=(x,i)` and `b=(x-e_i,i)` are the original outgoing
and incoming bonds. The index b in a spinor position is the original
contracted source spinor; a remains the original output spinor. Every
color, canonical occupation, gauge representation and spatial site is
retained. All statements use the positive transfer at theta zero.

## 1. Source absorption in its original order

For every entry of the original canonical source dictionary, the
one-density primitive is either `c^j T` or `T c^{j dagger}`, with
the original spinor permutation and signs [4, equation (11)]. The
inherited source bound, transported through the complete polar
factorization in [5, equations (7)--(9)], gives

\[
\begin{aligned}
&K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\\
&\quad=T^{1/2}
\left[T^{-1/2}K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]
K^{1/2}T^{-1/2}\right]T^{1/2},\\
&\left\|T^{-1/2}K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]
K^{1/2}T^{-1/2}\right\|\le\frac1{\sqrt{1+m}}.
\end{aligned}
\tag{2}
\]

The inverse-half compositions in (2) are initially on their natural
dense domains and extend boundedly by the complete polar factorization.
For annihilator and
creator rows the bracket is, respectively,
`T^{-1/2}c^jT^{1/2}` and `T^{1/2}c^{j dagger}T^{-1/2}`.
These are adjoints. The distinct opposite conjugation of a creator
is not substituted. Neither the source nor its complete density is
moved through a score, Haar derivative or transfer.

The retained-transfer bounds of [3, equations (10)--(11)] and their
adjoints are

\[
\left\|T^{1/2}
\left[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right]\right\|^2
\le
\frac{4\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(2)\beta^2(\log2)^2}\|T\|_{\mathrm{kin}},
\tag{3}
\]

\[
\left\|f\longmapsto
 (T^{1/2}L_e^j f)_{j=1}^3\right\|^2
\le
\frac{3\beta\,6^{3/2}\exp(6\pi/(1+m))}
 {2\exp(1)}\|T\|_{\mathrm{kin}}.
\tag{4}
\]

The norm in (4) is the norm of the full three-color operator column
into the direct sum of three copies of the original kinetic Hilbert
space. Its adjoint is the corresponding Haar row, since each Haar
generator is anti-Hermitian. The same estimates hold on the incoming
bond with all three right generators. No commutation with T is used.

Substituting (2) between (3) and (4) proves, for each original source
entry and color, the exact native bound

\[
\begin{aligned}
&\left\|
\left[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right]
\left[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
L_e^j\right\|\\
&\quad\le
\frac{\sqrt6\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(3/2)\log2\sqrt{(1+m)\beta}}
\|T\|_{\mathrm{kin}}.
\end{aligned}
\tag{5}
\]

The identical constant holds with the Haar derivative first and the
score last, and for both corresponding incoming right-generator
orders. It holds for both coherent rows in (2). Thus (5) bounds the
actual complete intervening fermion source.

## 2. Complete color contraction before taking norms

The three-color row of the brackets in (2) has squared norm at most
`3/(1+m)`. Combining that row with the full column (4) bounds the
entire color sum more sharply than three separate uses of (5):

\[
\begin{aligned}
&\left\|\sum_j
\left[\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right]
\left[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
L_e^j\right\|\\
&\quad\le
\frac{3\sqrt2\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(3/2)\log2\sqrt{(1+m)\beta}}
\|T\|_{\mathrm{kin}}.
\end{aligned}
\tag{6}
\]

For the reversed order, use the adjoint Haar row and the source
column. Both incoming orders have precisely the same bound. The
square of its numerical coefficient is `3 times 6=18`; all three
source colors and all three derivative colors remain contracted.

For the epsilon contraction, form the three-by-three operator matrix
whose row and column indices are the original Haar colors. Every row
and every column has exactly two nonzero entries, so the operator
Schur bound and (2) give

\[
\left\|
\left(
\sum_j\epsilon_{k\ell j}
 T^{-1/2}K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]
 K^{1/2}T^{-1/2}
\right)_{k,\ell=1}^3
\right\|
\le\frac2{\sqrt{1+m}}.
\tag{7}
\]

For arbitrary vectors in the three original color input positions,
Cauchy--Schwarz on each two-entry row gives a factor two. Every
squared input norm occurs in exactly two rows. The summed squared
output norm is therefore at most `4/(1+m)` times the complete squared
input norm. This proves (7) with every entry present.

Sandwich (7) between the full Haar row and column from (4). The
entire two-sided color sum satisfies

\[
\begin{aligned}
&\left\|\sum_{j,k,\ell}\epsilon_{k\ell j}
L_e^k\left[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
L_e^\ell\right\|\\
&\quad\le
\frac{3\beta\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(1)\sqrt{1+m}}\|T\|_{\mathrm{kin}}.
\end{aligned}
\tag{8}
\]

All right generators give the same estimate. In contrast to a
scalar coefficient bound, equations (6)--(8) retain the complete
fermion-density source in the middle of the two differentiations.

## 3. The whole symmetric density remainder

The original left/right brackets and the already proved complete
color reduction [2] give the following identity. The complete source
is left intact:

\[
\begin{aligned}
&\sum_{j,k,\ell}\epsilon_{k\ell j}
\Bigl(
\{L_e^\ell,[L_e^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\}
-\{R_b^\ell,[R_b^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\}
\Bigr)\\
&=\sum_j\{L_e^j+R_b^j,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}\\
&\quad+2\sum_{j,k,\ell}\epsilon_{k\ell j}
\Bigl(
 L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^\ell
-R_b^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^\ell
\Bigr).
\end{aligned}
\tag{9}
\]

After the complete spatial and Clifford contraction, the first line
on the right of (9), with its original coefficient `1/beta^2`, is
exactly `T_(chi^E_a)/beta`, including both outer transfer half-powers.
It cancels the same term on the left of [4, equation (10)]. The
remaining scalar is exactly `I_2(beta)/I_1(beta)`. This is the
inherited scalar absorption; no derivative of the full density has
been discarded.

Consequently the entire differential remainder after that absorption
is exactly

\[
\begin{aligned}
T^{1/2}\Biggl\{
&\frac2{\beta^2}\sum_{x,i,j,k,\ell}
(\gamma_0\gamma_i)_{ab}\epsilon_{k\ell j}
\Bigl(
 L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^\ell
-R_b^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^\ell
\Bigr)\\
&-\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Bigl[
\left(\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right)
 [K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^j\\
&\hspace{13mm}
+L_e^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 \left(\partial_\beta^{(e)}\log K
 -(\partial_\beta\log\lambda_0)I\right)\\
&\hspace{13mm}
+\left(\partial_\beta^{(b)}\log K
 -(\partial_\beta\log\lambda_0)I\right)
 [K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^j\\
&\hspace{13mm}
+R_b^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 \left(\partial_\beta^{(b)}\log K
 -(\partial_\beta\log\lambda_0)I\right)
\Bigr]\Biggr\}T^{1/2}.
\end{aligned}
\tag{10}
\]

This displays both coherent source orders through their original
dictionary, the two original bond orientations and all four score
orders. Equations (6) and (8) bound every term of (10), with no
additional source contact omitted.

## 4. Exact physical thermal powers and the spatial cost

The original normalization is

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{11}
\]

The complete color contractions in (6) and (8) are gauge invariant
at each x,i, for either orientation and for every original spinor
output. Thus each such complete contraction preserves the original
physical Hilbert space. Individual charged rows in (2) need not do
so; a physical Schatten inequality is applied only after their
complete color contraction.

On placing the whole mark (10) between the arcs in (11), its two
boundary half-powers leave exactly `(t-1)/2` and `(N-t-1)/2` beside
the middle expression in braces. Their sum is `(N-2)/2`. Schatten
Holder on the complete physical space therefore bounds each full
color-contracted middle by its operator norm times

\[
\bigl(\operatorname{Tr}_{\mathrm{phys}}T^{N-2}\bigr)^{1/2}.
\tag{12}
\]

Explicitly, the two Holder exponents are
`2(N-2)/(t-1)` and `2(N-2)/(N-t-1)`. Their reciprocals sum to
`1/2`; each corresponding trace power is exactly `N-2`.
These are the powers of the actual remainder, not those of a
different current or a different selected source.

The full four-spinor Hilbert--Schmidt norm is unchanged by each
original unitary Clifford matrix `gamma_0 gamma_i`. The four
canonical source entries give a factor `sqrt(4)=2`. Applying the
triangle inequality only after retaining each complete color sum,
all four score orders have total thermal norm at most

\[
\frac{72\sqrt2\,N^3\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(3/2)\beta^{3/2}\sqrt{1+m}\log2}
\|T\|_{\mathrm{kin}}
\bigl(\operatorname{Tr}_{\mathrm{phys}}T^{N-2}\bigr)^{1/2}.
\tag{13}
\]

The factors multiplying (6) are exactly
`2 times 4 times 3N^3 / beta=24N^3/beta`.
The entire two-sided Haar term has total thermal norm at most

\[
\frac{72N^3\,6^{3/2}\exp(6\pi/(1+m))}
 {\exp(1)\beta\sqrt{1+m}}
\|T\|_{\mathrm{kin}}
\bigl(\operatorname{Tr}_{\mathrm{phys}}T^{N-2}\bigr)^{1/2}.
\tag{14}
\]

Here the factors multiplying (8) are exactly
`2 times 2 times 3N^3 times 2/beta^2=24N^3/beta^2`.
Equations (13)--(14) preserve the complete spatial current sum.
The explicit `N^3` is the global triangle cost; no cancellation
between distinct spatial sites, electric and magnetic currents,
or the two original thermal orientations is assumed.

It follows that the norm of the whole thermally placed expression
(10), summed over all original spinor outputs as in (11), is at most

\[
\boxed{
\frac{72N^3\,6^{3/2}\exp(6\pi/(1+m))}{\sqrt{1+m}}
\left[
\frac1{\exp(1)\beta}
+\frac{\sqrt2}{\exp(3/2)\beta^{3/2}\log2}
\right]
\|T\|_{\mathrm{kin}}
\bigl(\operatorname{Tr}_{\mathrm{phys}}T^{N-2}\bigr)^{1/2}.
}
\tag{15}
\]

Dividing its square by the actual complete-current norm (11)
leaves the explicit upper bound

\[
\boxed{
\frac{1119744\,N^3\exp(12\pi/(1+m))}{1+m}
\left[
\frac1{\exp(1)\beta}
+\frac{\sqrt2}{\exp(3/2)\beta^{3/2}\log2}
\right]^2
\frac{\|T\|_{\mathrm{kin}}^2
 \operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
 {Z_Nc_2(t)}.
}
\tag{16}
\]

At the required `K_0=1`, `beta=4 log N`, this is exactly

\[
\frac{69984\,N^3\exp(12\pi/(1+m))}{1+m}
\left[
\frac1{\exp(1)\log N}
+\frac1{\sqrt2\exp(3/2)(\log N)^{3/2}\log2}
\right]^2
\frac{\|T\|_{\mathrm{kin}}^2
 \operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
 {Z_Nc_2(N/3)}.
\tag{17}
\]

The quotient in (16)--(17) has not been bounded by a suitable
vanishing rate. The scalar powers of beta alone therefore do not
prove a current-relative small remainder. Same-period Holder
methods in [1, section 4] offer alternative absolute estimates;
they also require a comparison to the original current signal.

## 5. Exact potential-frame connection, for both coherent orders

The following identity locates the differentiated density without
introducing a new connection symbol. The original D_i^j is the
complete incoming-plus-outgoing Haar derivative in [1, equation
(14)]. It commutes with the bare canonical rows. On the full smooth
core, ordinary factor composition gives

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{-1/2}
 \{D_i^j,c^jvF_m^{\mathrm{can}}\}
 (vF_m^{\mathrm{can}})^{-1/2}\\
&=(F_m^{\mathrm{can}})^{-1/2}c^j(F_m^{\mathrm{can}})^{1/2}
\Bigl[
2D_i^j
+(F_m^{\mathrm{can}})^{-1/2}
 [D_i^j,(F_m^{\mathrm{can}})^{1/2}]\\
&\hspace{48mm}
-[D_i^j,(F_m^{\mathrm{can}})^{1/2}]
 (F_m^{\mathrm{can}})^{-1/2}
\Bigr],\\[1mm]
&(vF_m^{\mathrm{can}})^{-1/2}
 \{D_i^j,vF_m^{\mathrm{can}}c^{j\dagger}\}
 (vF_m^{\mathrm{can}})^{-1/2}\\
&=\Bigl[
2D_i^j
+(F_m^{\mathrm{can}})^{-1/2}
 [D_i^j,(F_m^{\mathrm{can}})^{1/2}]\\
&\hspace{11mm}
-[D_i^j,(F_m^{\mathrm{can}})^{1/2}]
 (F_m^{\mathrm{can}})^{-1/2}
\Bigr]
(F_m^{\mathrm{can}})^{1/2}c^{j\dagger}(F_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{18}
\]

To check the scalar cancellation, the intermediate bracket before
splitting the positive scalar v from the density is exactly

\[
2D_i^j
+(vF_m^{\mathrm{can}})^{-1/2}
 [D_i^j,(vF_m^{\mathrm{can}})^{1/2}]
-[D_i^j,(vF_m^{\mathrm{can}})^{1/2}]
 (vF_m^{\mathrm{can}})^{-1/2}.
\tag{19}
\]

The last two terms contain equal `D_i^j log v/2` contributions
with opposite signs. Their cancellation is exact. Their remaining
fermion-density terms are the full bracket in (18). That bracket
is anti-Hermitian on the smooth core: the derivative is
anti-Hermitian, `[D_i^j,(F_m^{can})^{1/2}]` is Hermitian, and
the last two factors are adjoints. Its order is on the right of
the annihilator source and on the left of the creator source.
It cannot be commuted through either source.

Equations (18)--(19) do not remove the density connection or its
source contacts. Returning to the kinetic frame requires the full
polar transformation. The source map continues to map a joint
Berezin coefficient with all contacts, rather than multiplying
separately mapped coincident fields. These identities locate the
exact remaining first-order operator; they do not prove a lower
bound for the complete electric-plus-magnetic current.

## 6. Scientific scope and verification

The actual ordered remainder now has the explicit absolute bounds
(15)--(17). The same-current source frame of [5, equation (13)]
controls additional balanced sources applied to an already fixed
complete-current column. It does not express the middle in (10)
as a bounded multiple of that column, and therefore does not cancel
the quotient in (16). All mixed electric/magnetic terms remain in
the original denominator (11).

No numerator endpoint sign, admissible tuned mass, full interacting
integral, controlled mass residual, or additional completion credit
is asserted. The score, criteria, weights and assessments remain
unchanged by this note.

`verify_ordered_remainder_algebra.py` checks the two exact
noncommutative source orders in (18), the two scalar derivative
terms in (19), the three-color Schur count, the thermal exponents
and the complete constants in (13)--(17). It does not verify the
missing physical comparison by a finite calculation.

## Immutable dependencies and attribution

1. `b08_running_domain/response/polynomial_full_current_response.md`,
   Git blob `30eacc3a0a63b289689f6081e673376358205ea8`: original
   complete coherent source orders, sharp half-source bound,
   polar factorization and same-period physical Holder method.
2. `b08_physical_sign_search_20261128/ward_mass/complete_color_traced_remainder.md`,
   Git blob `82d971e5d800ed2eab2121ef6b3b9adf6c194d92`: the
   already proved two-sided Haar identity and its original signs.
3. `b08_weighted_current_20261129/moments/weighted_score_and_haar_forms.md`,
   SHA-256 `cdf58f968065b2cdff847de8e8101805e5124d824410fdc1d0c8e9ed8c3c7eff`:
   the local density envelope and complete retained-transfer
   score/Haar moment bounds.
4. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   Git blob `e28de0d620e754a6f6b657abe6eea04a14abf6ca`: all four
   original score orders, symmetric remainder, complete physical
   denominator and exact outer half-powers.
5. `../thermal/full_transfer_source_frame.md`, equations (7)--(13):
   this packet's explicit full-transfer source absorption, retained
   operator-valued contact and same-current paired application of
   the inherited complete-source theorem. It introduces no new
   source normalization.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ordered_source`.
