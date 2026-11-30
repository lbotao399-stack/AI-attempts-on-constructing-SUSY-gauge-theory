# Conditional center integration and an explicit enclosure at the actual current

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/anchor_haar`.
Input PR #239: `a3332e6d445366384854f5ca3e9ce80ce0f28ff1`;
tree `1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

The complete interacting numerator at the admissible mass `m=0` has
the explicit, certified real enclosure (13). It contains zero and is
**not a signed anchor**. The calculation performs the exact independent
center changes before estimating, contracts the complete spatial source
row before its norm, and uses the proved lower bound for the same
actual `Z_N c_2`. The remaining signed adjoint-Haar mean in (2) has
not been numerically evaluated. No endpoint bracket, determinant
margin, or admissible small-ratio sequence follows. The reviewed score
remains `1011/25 = 40.44`; completion credit is zero.

## 1. The complete signed conditional integral

Keep the exact original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,
\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The hatted quantities with arguments `(U,m)` below are the original
oriented Berezin source polynomials, before gauge integration. A hat
without a gauge argument is their full original Wilson-weighted Haar
integral. In particular, `Z_N c_2` is the complete positive long-time
current, at the same mass as the numerator. These are the inherited
notations; the full source is unchanged.

The [complete joint-center identity][center], equation (5), gives

\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\frac1{2(Z_Nc_2)^2}\int dU\,dV\,
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\quad\times\sinh\!\left(
\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\quad\times\Big\{
\widehat\tau_1(U,m)
[\partial_0^c\widehat c_1(V,m)-\widehat\tau_2(V,m)]\\
&\qquad-\widehat\tau_2(U,m)
[\partial_0^c\widehat c_2(V,m)-\widehat\tau_1(V,m)]\\
&\qquad-\widehat\tau_1(V,m)
[\partial_0^c\widehat c_1(U,m)-\widehat\tau_2(U,m)]\\
&\qquad+\widehat\tau_2(V,m)
[\partial_0^c\widehat c_2(U,m)-\widehat\tau_1(U,m)]
\Big\}.
\end{aligned}
\tag{2}
\]

Here `x_p=tr_2(U_p)/2` is the original Wilson plaquette variable, so
`-1 <= x_p <= 1`. Both Haar measures are normalized and retain all
original links. The two histories have independent links, momenta,
Pfaffian coefficients, and thermal arcs.

For completeness, the finite conditional calculation behind (2) is
the following. In each history change all spatial links on slices
`t-1,t+1` by the central element `-I_2`. Exactly `6N^3` links and
`12N^3` temporal plaquettes change sign. All four electric clover
leaves at each sink slice are odd, all magnetic sink leaves and the
full probe at zero are even, and the entire adjoint Wilson matrix is
unchanged. The first and second magnetic combinations in (2) are
exactly the two readouts of `partial_0^c chi^B`; their probes remain
the full `chi(0)`.

The first-history odd source and second-history even source give the
product of a Wilson sinh and a Wilson cosh. Exchange the two entire
histories in half the integral. The sum and difference hyperbolic
identities each have coefficient `1/4`. Applying the first-history
center change to the sum term gives the difference term, including
both source signs. Therefore their two complete integrals are equal,
and (2) has coefficient `1/2`. No source-symmetric integral was set
to zero. The verifier checks this complete four-center orbit with
independent formal exponential variables and all four source terms.

The [unmarked selected-staple sums][unmarked] can be performed before
this calculation: their exact normalized averages commute with these
center changes. Their full even factors remain; their signs are
integrated before any squared estimate. The [nine complete weighted
source products][contraction] retain every mixed group if a character
remainder is subsequently used. The present estimate uses the exact
Wilson weight in (2), changes no character cutoff, and never uses an
unweighted Haar cancellation to assign a weighted physical mean.

## 2. The complete singular-chart Pfaffian bound

The [original current and action][ward] use

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^3
\big[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\big].
\tag{3}
\]

Every `T_mu` is a unitary adjoint shift, including its antiperiodic
temporal seam sign, and commutes with the spin matrices. For each
complete directional hopping pair, the cross products vanish because
`(1-gamma_mu)(1+gamma_mu)=0`, while
`(1-gamma_mu)^2+(1+gamma_mu)^2=4I`. Its product with its adjoint is
therefore the identity. All four directions are retained, giving

\[
\left\|\frac12\big[(1-\gamma_\mu)T_\mu
 +(1+\gamma_\mu)T_\mu^\dagger\big]\right\|=1,
\qquad
\|D_W(m)\|\le |m+4|+4\le8+|m|.
\tag{4}
\]

The matrix `C D_W(m)` is skew-symmetric of full size `12N^4`.
The original charge-conjugation matrix is unitary and its oriented
normalization has `|Pf(C)|=1`. An invertible complex skew-symmetric
matrix has a unitary skew normal form with `6N^4` two-by-two blocks.
Each block supplies one nonnegative singular value twice and one
factor to the absolute Pfaffian. Multiplying its inverse by its
Pfaffian cancels precisely one factor in the block of largest inverse
norm. The remaining `6N^4-1` factors are each bounded by the full
operator norm. Consequently

\[
\left\|
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
(CD_W(m))^{-1}
\right\|
\le (8+|m|)^{6N^4-1}.
\tag{5}
\]

The expression on the left is the complete oriented two-source
Pfaffian cofactor matrix. Its entries are the signed complementary
Pfaffian polynomials. Equation (5) extends to every singular chart
by continuity of that polynomial matrix. The inverse and Pfaffian
are not estimated separately near a kernel. No absolute Pfaffian
replaces the original oriented Pfaffian in (2); only a modulus bound
is taken after the full polynomial has been formed.

## 3. The full spatial row before its norm

For a linear spinor source, its coefficient row maps the full
site-color-spinor field to its four original output spinors. Its
Frobenius norm squared is the trace of the row times its adjoint.
No spinor output, spatial position, or curvature plane is removed.

The [original clover normalization][ward] and the [complete electric
row calculation][electric] give, for each curvature plane,

\[
F_{\mu\nu}^c=-\frac12\sum_{p\in\mathrm{clover}_{\mu\nu}}u_c(p),
\qquad \sum_c|F_{\mu\nu}^c|^2\le4.
\tag{6}
\]

Here the existing `u_c(p)` are the three SU(2) vector coefficients
of each plaquette, whose squared sum is at most one. The factor
`-1/2` follows from `T_c=-i sigma_c/2` and the factor `1/8` in the
four-leaf clover. The original Clifford convention is
`gamma(F^c)=sum_(mu<nu) gamma_mu gamma_nu F_(mu,nu)^c`.
Its complete four-spinor trace satisfies

\[
\operatorname{tr}\big[
 (\gamma_\mu\gamma_\nu)^\dagger
 \gamma_\rho\gamma_\sigma\big]
=4\delta_{\mu\rho}\delta_{\nu\sigma}
\quad(\mu<\nu,\ \rho<\sigma).
\tag{7}
\]

Thus the full probe row has squared norm

\[
\sum_c\operatorname{tr}
 \big[\gamma(F^c(0))^\dagger\gamma(F^c(0))\big]
=4\sum_{\mu<\nu,c}|F_{\mu\nu}^c(0)|^2\le96.
\tag{8}
\]

Combine the complete spatial sum and the two centered time slices
before taking a norm. Their field coordinates are disjoint. The
complete electric centered row consequently has squared norm

\[
\begin{aligned}
&\frac14\sum_{\vec x}4\sum_{i=1}^3\sum_c
\big[|F_{0i}^c(t+1,\vec x)|^2
    +|F_{0i}^c(t-1,\vec x)|^2\big]\\
&\hspace{80pt}\le\frac14(48N^3+48N^3)=24N^3.
\end{aligned}
\tag{9}
\]

The magnetic centered row has exactly the same bound: replace all
three temporal planes in (9) by all three spatial planes. The source
coefficients `+1/2,-1/2` are retained before squaring. Multiplication
by `gamma_0`, by `C`, or by their product in the original two readouts
has norm one. The Frobenius trace inequality with the entire cofactor
matrix (5) and the entire probe row (8) therefore yields

\[
\begin{gathered}
|\widehat\tau_1(U,m)|,
\quad |\widehat\tau_2(U,m)|,
\quad |\partial_0^c\widehat c_1(U,m)-\widehat\tau_2(U,m)|,
\quad |\partial_0^c\widehat c_2(U,m)-\widehat\tau_1(U,m)|\\
\le \sqrt{24N^3}\sqrt{96}\,(8+|m|)^{6N^4-1}
=48N^{3/2}(8+|m|)^{6N^4-1}.
\end{gathered}
\tag{10}
\]

These are modulus bounds; no reality or sign of a fixed-field
coefficient is needed. The `N^{3/2}` follows from the complete
spatial coefficient row, not from replacing the source by one site
and multiplying an independently estimated scalar response.

## 4. The Wilson factor and the same actual denominator

The two histories have `12N^4` plaquettes altogether. Their retained
four-slab sets have `24N^3` plaquettes altogether. Hence the common
exponential in (2) is at most `exp(-24 beta_N N^3)`, and the
absolute difference of their two slab sums is at most `24N^3`.
Keeping the Wilson sinh through this exact estimate gives

\[
\begin{aligned}
&\left|
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]
\sinh\!\left(\beta_N
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\right|\\
&\quad\le e^{-24\beta_NN^3}\sinh(24\beta_NN^3)
=\frac{1-e^{-48\beta_NN^3}}2
=\frac{1-N^{-192N^3}}2,\\[2pt]
&|P|\le2304N^3(8+|m|)^{12N^4-2}
 (1-N^{-192N^3}).
\end{aligned}
\tag{11}
\]

The last line includes the original `1/2` in (2), all four source
products, and normalized Haar mass one. It is a bound for the entire
signed interacting integral. It is not a value assigned to its
uncomputed signed center.

The [proved complete-current normalization][normalization], equation
(3), holds throughout (1) and gives

\[
\begin{aligned}
Z_Nc_2(t)&\ge
\frac{e^{-(2200N-6800)N^3}}
 {N^3(4\log N)^{64(N-3)N^3}}>0,\\[2pt]
\left|\frac{P}{(Z_Nc_2)^2}\right|
&\le2304N^9(8+|m|)^{12N^4-2}
 e^{2(2200N-6800)N^3}
 (4\log N)^{128(N-3)N^3}
 (1-N^{-192N^3}).
\end{aligned}
\tag{12}
\]

No vacuum partition or bare-reference signal replaces this divisor.
The original canonical field normalization and oriented measure are
the same in (3), (5), and (12).

## 5. A fully explicit N=36 enclosure, with its precise failure

Choose the admissible mass `m=0` and retain the full interacting
Wilson weight at `beta_36=4 log 36`, with `t=12`. This is an
evaluation point for the actual theory, not an assumption that zero
bare mass is the tuned physical mass. The original integrated
responses are real by their complete transfer and Clifford reality
identities in the [original condition][condition]. Equation (12) is
therefore the following certified real interval:

\[
\boxed{
\begin{aligned}
&-2304\cdot36^9\cdot8^{20155390}
 e^{6755788800}(4\log36)^{197074944}
 (1-36^{-8957952})\\
&\quad\le
\left.\frac{P}{(Z_{36}c_2(12))^2}\right|_{m=0,\ \beta=4\log36}
\\
&\quad\le
2304\cdot36^9\cdot8^{20155390}
 e^{6755788800}(4\log36)^{197074944}
 (1-36^{-8957952}).
\end{aligned}}
\tag{13}
\]

Every number is exact. The arithmetic is

\[
\begin{gathered}
36^3=46656,\qquad36^4=1679616,\qquad
4\cdot36^4=6718464,\\
12\cdot36^4=20155392,\qquad
6\cdot36^4=10077696,\qquad
12\cdot36^4-2=20155390,\\
12\cdot36^3=559872,\qquad
192\cdot36^3=8957952,\\
(2200\cdot36-6800)36^3=3377894400,\\
64(36-3)36^3=98537472,\qquad
128(36-3)36^3=197074944,\\
Z_{36}c_2(12)\ge
\frac{e^{-3377894400}}
 {46656(4\log36)^{98537472}}.
\end{gathered}
\tag{14}
\]

The gauge-link count and Grassmann dimension in (14) describe the
full problem; they are not a complexity lower bound. The joined
verifier performs the finite Clifford, center-orbit, and exact
integer calculations needed by (4)–(14). It does not construct the
full interacting Pfaffian tensor or perform its remaining continuous
Haar integration. No numerical values for either signed part of
that Haar integral are claimed.

The unresolved signed pairing is exactly the four-term brace in
(2) multiplied by its displayed common Wilson factor and Wilson
sinh, integrated over both complete histories. It has a computable
universal modulus majorant (11), but its positive and negative
contributions have not been separated at the scale `(Z_N c_2)^2`.
The radius in (13) is strictly positive, so (13) includes zero and
supplies neither a positive nor a negative anchor.

The [complete mass-reflection audit](../reflection/complete_mass_reflection_anchor_audit.md)
retains the Wilson insertion at mass zero. Its complete paired
insertion defect is compatible with (2); no vacuum or current
identity cancels its source wedge. Consequently no two-mass
transport has been activated to assert a physical sign from (13).

## 6. The uniform obligation and unchanged acceptance

Equation (12) is uniform in the original period and mass window, but
its explicit radius grows. It gives no signed lower margin, no
shrinking current-normalized covariance error, and no admissible
small-ratio sequence. A uniform extension of a genuinely signed
N=36 result would have to control the *same* complete signed pairing
(2), including its error relative to `(Z_N c_2)^2`, for the required
unbounded original periods and chosen admissible masses. A mass
transport estimate must be combined with a sufficiently precise
certified anchor enclosure at an actual mass, using its actual-current
normalization. An exact zero or a sufficiently narrow interval that
crosses zero could suffice when signed transport separates the two
endpoint enclosures. An unevaluated center is not an anchor enclosure.

In the transfer representation the two independent histories retain
their original gamma-zero weights and the full mismatch

\[
(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2.
\tag{15}
\]

The full-field norm in (5) neither equates those histories nor turns
the gamma-zero readout into an unsigned current norm. The inherited
unweighted `P=0` relation does not cancel (15). Both ordered transfer
commutators and every source contact remain in the full current
dictionary. In the Ward representation of `P`, all Wilson, cubic,
and scalar contact terms are still the same original terms; the
exact current-row identity used in (2) has not altered that Ward
identity.

Acceptance still requires actual opposite numerator signs at two
admissible masses at the same original parameters and a determinant
margin on the resulting possible-zero set, or the original
admissible small-ratio criterion with its full quantifiers. The
electric margin `(A+C)/G_+` at those zeros remains unproved. No
fixed-field conditional-current assertion, selected transition
band, source replacement, or larger character cutoff is used here.
Direct Ward and the canonical ledger are unchanged.

This directory contributes **one** joined analytic enclosure method
group and **zero** diagnostic method groups. The inherited center,
reflection, and denominator identities are inputs to that single
bound; their reuse adds no separate group. Physical sign, physical
anchor, endpoint bracket, determinant margin, admissible sequence,
and new completion credit are all false or zero in the receipt.

[ward]: ../../b08_bv_current_margin_20261129/source/inputs/current_and_ward.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[center]: ../../b08_bv_longitudinal_20261130/haar/complete_joint_center_longitudinal_pairing.md
[unmarked]: ../../b08_bv_longitudinal_20261130/haar/inputs/complete_vacuum_mean_integration.md
[contraction]: ../../b08_bv_longitudinal_20261130/haar/inputs/complete_electric_center_contraction.md
[electric]: ../../b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
[normalization]: ../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md
