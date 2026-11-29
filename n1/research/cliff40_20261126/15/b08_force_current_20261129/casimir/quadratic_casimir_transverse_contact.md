# Quadratic-Casimir test of the complete ordered-source comparison

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/force_casimir_comparison`.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR 221, `673c63e3422c158c5b1def06541a77e08d8e5579`,
tree `d20727d58ed1eeb38ec66d001dd252f1268a8dfb`.
The independent BV/QME and mass lanes are not imported or modified.

This calculation tests a specific proposed factorization: replacing a
quadratic score on either side of the entire source by Haar derivatives
on the electric anticommutator current. In one commuting generator the
identity is exact. With the original three-color Casimir, transverse
derivatives of the **complete** source remain. The calculation below
retains them, the opposite orientation, and the exact score remainder.
It gives no small integrated bound and earns no new scored leaf.

## 1. Inherited input and the precise proposed factorization

Keep the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\]

Use the inherited kinetic presentation
`T=K^(1/2)vF_m^can K^(1/2)`, with the same polar change applied to
every complete marked operator and every thermal factor. The outgoing
bond is `e=(x,i)` and the incoming bond is `b=(x-e_i,i)`; a spinor
subscript b has its separate original meaning. The Haar signs are

\[
[L_e^k,L_e^\ell]=-\epsilon_{k\ell j}L_e^j,
\qquad
[R_b^k,R_b^\ell]=+\epsilon_{k\ell j}R_b^j.
\tag{1}
\]

The complete all-score anticommutator/double-commutator identity is
already proved in [1, equations (7)–(8)]. It is **not a new result of
this packet**. The post-absorption native differential remainder,
including all four score orders and its two epsilon terms, is [2,
equation (10)]. In particular its epsilon coefficient is `2/beta^2`,
with outgoing minus incoming orientation, and its score coefficient is
`-1/beta`. The scalar absorption is not repeated or changed.

The elementary one-generator equality behind the proposed comparison
is

\[
L_e^jL_e^j
[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^j
+L_e^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
L_e^jL_e^j
=L_e^j\{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[
\lambda_b^j(x)]K^{1/2}\}L_e^j.
\tag{2}
\]

Equation (2) needs no commutation of its full middle source. It does
not replace the three-color Casimir by the square of that one
generator.

## 2. Exact three-color calculation

For each original color j, direct multiplication gives

\[
\begin{aligned}
&-\sum_k(L_e^k)^2
[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^j
-L_e^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
\sum_k(L_e^k)^2\\
&=-\sum_k L_e^k
\{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
L_e^k\\
&\quad+\sum_k\Bigl(
L_e^j[L_e^k,K^{1/2}vF_m^{\mathrm{can}}[
\lambda_b^j(x)]K^{1/2}]L_e^k
-L_e^k[L_e^k,K^{1/2}vF_m^{\mathrm{can}}[
\lambda_b^j(x)]K^{1/2}]L_e^j\Bigr)\\
&\quad-2\sum_{k,\ell}\epsilon_{k\ell j}
L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
L_e^\ell .
\end{aligned}
\tag{3}
\]

The full incoming identity is

\[
\begin{aligned}
&-\sum_k(R_b^k)^2
[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^j
-R_b^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
\sum_k(R_b^k)^2\\
&=-\sum_k R_b^k
\{R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
R_b^k\\
&\quad+\sum_k\Bigl(
R_b^j[R_b^k,K^{1/2}vF_m^{\mathrm{can}}[
\lambda_b^j(x)]K^{1/2}]R_b^k
-R_b^k[R_b^k,K^{1/2}vF_m^{\mathrm{can}}[
\lambda_b^j(x)]K^{1/2}]R_b^j\Bigr)\\
&\quad+2\sum_{k,\ell}\epsilon_{k\ell j}
R_b^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
R_b^\ell .
\end{aligned}
\tag{4}
\]

To verify the signs, subtract the first line on the right from the
left, expand each source commutator, and retain the two remaining
generator brackets. In (3) their sum is

\[
\begin{aligned}
\sum_k\Bigl(&[L_e^k,L_e^j]
[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^k\\
&-L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
[L_e^k,L_e^j]\Bigr)
=-2\sum_{k,\ell}\epsilon_{k\ell j}
L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
L_e^\ell .
\end{aligned}
\tag{5}
\]

Reversing the Lie sign proves the final plus two in (4). Every
remaining term is the second line of (3) or (4), containing a derivative
of the full middle source. These are exact identities on the original
common smooth domain. Their proof does not use a finite representation
restriction or a scalar gauge symbol.

## 3. The actual score is not replaced by a quadratic expression

For the outgoing and incoming scores use only the exact additions
and subtractions

\[
\begin{aligned}
\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I
&=-\frac2{\beta^2}\sum_k(L_e^k)^2
+\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I
+\frac2{\beta^2}\sum_k(L_e^k)^2\right],\\
\partial_\beta^{(b)}\log K-(\partial_\beta\log\lambda_0)I
&=-\frac2{\beta^2}\sum_k(R_b^k)^2
+\left[\partial_\beta^{(b)}\log K
-(\partial_\beta\log\lambda_0)I
+\frac2{\beta^2}\sum_k(R_b^k)^2\right],\\
\lambda_0(\beta)&=2e^{-\beta}I_1(\beta)/\beta.
\end{aligned}
\tag{6}
\]

The square brackets in (6) are retained in all four original score
orders. No bound or asymptotic replacement of those brackets is
asserted. The coefficient two is an explicit choice of exact split;
the identity does not say that this quadratic part approximates the
exact score in the physical norm.

Substituting (3)–(6) into [2, equation (10)] gives the following
coefficients, before the unchanged spatial and Clifford contraction
and outer transfer half-powers:

| Entire displayed operator | Exact coefficient |
|---|---:|
| The outgoing sum `sum_k L_e^k {L_e^j, entire source} L_e^k` and its incoming counterpart | `2/beta^3` |
| The complete transverse source-commutator line of (3) and of (4) | `-2/beta^3` |
| The outgoing epsilon word minus the incoming epsilon word, each with its complete middle source | `2/beta^2+4/beta^3` |
| Each of the four original score orders, with its score replaced by the corresponding retained square bracket in (6) | `-1/beta` |

This table specifies an exact reassembly of the **whole** original
differential remainder. In particular the native epsilon term does
not remove the transverse lines of (3)–(4). The first row is also
only a differentiated electric primitive at this stage; it has not
become a bounded multiplier of the complete electric-plus-magnetic
current. Neither this row nor the other rows are bounded separately
by an unmarked trace.

## 4. Full source response and the attempted Dirac move

The exact coherent orders are inherited from [3, equation (11)]:

\[
K^{1/2}vF_m^{\mathrm{can}}[\psi_b^j(x)]K^{1/2}=c_b^j(x)T,
\qquad
K^{1/2}vF_m^{\mathrm{can}}[\bar\psi_b^j(x)]K^{1/2}
=Tc_b^{j\dagger}(x).
\tag{7}
\]

Apply the original four-spinor Majorana dictionary to both, without
exchanging them. In their fixed original coherent frame the transverse
derivatives in (3)–(4) are exactly

\[
\begin{aligned}
&[L_e^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\\
&=-K^{1/2}vF_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\left\{
\beta L_e^k\sum_{p\ \mathrm{spatial}}
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
+\tfrac12\lambda^TC(L_e^kD_W(m))\lambda
\right\}\right]K^{1/2},\\
&[R_b^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\\
&=-K^{1/2}vF_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)\left\{
\beta R_b^k\sum_{p\ \mathrm{spatial}}
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
+\tfrac12\lambda^TC(R_b^kD_W(m))\lambda
\right\}\right]K^{1/2}.
\end{aligned}
\tag{8}
\]

Here the canonical source map acts on the whole displayed polynomial;
it is not a product of separately mapped sources. The full response
formula and its matching to the original Wilson bilinear are inherited
from [4]. Pairing its cubic part with the opposite complete current
retains the four-gluino insertion. Both hopping orientations in each
derivative of `D_W(m)` remain.

The inverse-free density **source-order** contact in PR 220 acts on a
linear Wilson stencil. Equation (8) is instead a **gauge derivative**
of the density. Applying the original Berezin equation [5, equation
(13)] to its complete bilinear spectator gives, at the separated
marked slice, the exact identity

\[
\begin{aligned}
&\left\langle
(D_W(m)\lambda)_a^j(x,t)
\left[\lambda^TC(L_e^kD_W(m))\lambda\right]
\sum_y\chi(0,y)^T\right\rangle\\
&\qquad=2\left\langle
((L_e^kD_W(m))\lambda)_a^j(x,t)
\sum_y\chi(0,y)^T\right\rangle.
\end{aligned}
\tag{9}
\]

The same equality holds with `R_b^k`, with the opposite source
placement, and with every unchanged gauge-only coefficient multiplying
both sides. All original spinor outputs are retained. Its proof is the
left Grassmann derivative of an even bilinear: antisymmetry of
`C(L_e^kD_W)` gives the factor two. The derivative of the opposite
source is zero because its gluino is on the separated slice. The
equation is valid as a finite Berezin-polynomial identity, including
singular Dirac strata.

Equation (9) removes a factor `D_W(m)lambda`, not the original bare
`lambda` in (8). It therefore does not delete that cubic source. A
differentiation of the separated linear equation of motion returns
precisely (9), with the factor one half from differentiating the
fermion action. There is no new contraction coefficient for the
actual whole remainder. Replacing `D_W(m)lambda` by the original
source would need an additional comparison and is not performed.

## 5. Original physical pairing and outcome

The two outer half-powers of the original differential mark remain.
After its insertion at the original cut, the powers adjacent to each
one-density primitive in (3)–(8) are therefore exactly

\[
T^{(t-1)/2}\quad\hbox{and}\quad T^{(N-t-1)/2}.
\tag{10}
\]

No charged link, source row or derivative has been moved through
either arc. All original representations and all `2^(6N^3)`
occupations remain analytically. Both conjugate placements have their
original factor one half. Their signed pairing is with the complete
current, whose unchanged denominator is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{11}
\]

The complete magnetic complement and both electric–magnetic
interference terms remain in the overall PR 221 equation (10)
comparison. None of (3)–(10) removes them or bounds the signed
force–magnetic–current residual after the remaining integrations.
No positive probability law is assigned to that signed functional.

The test rules out using (2) as the asserted three-color factorization
without its transverse terms. It does **not** rule out a cancellation
of the complete integrated expression. The next needed estimate still
concerns the whole force/source response in (8), its complete source
orders, and the magnetic term, jointly at (11). An isolated quadratic
score calculation cannot supply it. No physical numerator sign,
admissible same-mass tune, `N`-scaled residual limit or new scoring leaf
is proved. The full interacting `N=36` integral was not executed.

## 6. Exact checks and immutable sources

The companion checker has three groups. First it checks (3)–(5) for all
three colors and both Lie signs with an arbitrary full matrix payload
on the complete spin-one plus spin-one-half direct sum. Second it
checks the exact score split and every reassembly coefficient using
two independent score eigenvalues, without substituting a quadratic
score for them. Third it checks the bilinear derivative behind (9)
with all twelve marked Majorana positions, all twelve opposite-source
positions and all four output rows. The full antisymmetric bilinear
has 66 independent coefficients. Omission of the transverse terms or
of one bilinear derivative contribution is detected.

These finite spaces audit the displayed algebra. They are not the
original physical Hilbert space, a truncation of its representations,
an original gauge integral, or evidence of an asymptotic estimate.
The unrestricted identities follow from the derivation and finite
Berezin rules above.

Paths below are relative to `n1/research/cliff40_20261126/15` at the
declared immutable input.

1. `b08_relative_ordered_20261129/symbol/complete_ordered_source_tangent.md`,
   equations (7)–(9): inherited all-score identity and complete tangent.
2. `b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md`,
   equations (9)–(10): post-absorption native differential remainder.
3. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (2)–(4), (10)–(13): common kinetic presentation, both
   complete source orders and original thermal padding.
4. `b08_native_transport_20261129/physical/native_signed_force_pairing.md`,
   equations (3)–(5): complete density and Wilson-bilinear force response.
5. `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (2), (13): original Wilson operator and full Berezin rule.
6. `b08_joint_density_20261129/ward/joint_density_contact_ward.md`,
   equations (6), (9)–(12): distinct linear source-order contact and
   exact coefficient-one recombination.
7. `b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`,
   equations (9)–(10): actual combined signed force/current residual.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/force_casimir_comparison`.
