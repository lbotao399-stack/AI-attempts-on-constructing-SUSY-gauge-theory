# Exact connected Haar pairing with the complete separated current

29 November 2026, America/New_York. Human operator: Li Botao.
Authors: ChatGPT, GPT-6 Astra Pro, `/root` and `/root/connected_haar`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`,
tree `36706dd80a25bc746d3040e3a9e96902b50e7b57`, reviewed score 40.44.
This packet is separate from the mass-response work in PR 206.

**Proved:** the original complete separated current has an exact signed
connected pairing with the complete four-dimensional Haar score square
minus the action Hessian. Its ratio to the actual complete integrated
current is exactly minus six. With the explicitly displayed factor
`beta^(-2)`, its modulus is exactly `6/beta^2`. The temporal-link
restriction instead gives the complete electric/current interference
pairing, with its coefficient and both insertion orders retained.

**Not proved:** identification of this complete score insertion with
the native ordered electric remainder, a bound for that remainder,
a physical numerator sign, or admissible tuned masses. The result
does not complete an existing scoring leaf. No ledger, assessment,
criterion, weight, prior packet or mass-response file is modified.

The central observation that the complete separated clover product is
an eigenfunction of the original full link-Haar Laplacian was supplied
by `/root`. `/root/connected_haar` checked the support and representation
constants, expanded the full action insertion, derived its directional
and beta-response forms, and wrote the exact finite verifier below.
This author/coauthor verification is not a distinct acceptance review.

## 1. Original sources, derivatives and signed normalization

Keep the full original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad \beta\ge4.
\tag{1}
\]

The four-dimensional left Haar derivative `X_(e,j)` is the original
derivative under `U_e -> exp(s T_j) U_e`, where
`T_j=-i sigma_j/2`. It acts on all original links and leaves the
original site gluino variables fixed. This derivative is not the
one-bond kinetic beta score of the transfer presentation. The sum
over e below contains all `4N^4` four-dimensional links and the sum
over j contains all three original colors.

Use the original full action and readout, without a new source alias:

\[
\begin{aligned}
S_{\mathrm{total}}
&=\frac{S_W}{g^2}+\frac12\lambda^TC D_W(m)\lambda\\
&=\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 +\frac12\lambda^TC D_W(m)\lambda,\\
c_2(t)&=\ell_2\!\left(\langle\chi_t\chi(0)^T\rangle_m\right),
\qquad \ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G),
\qquad \chi_t=\sum_{\vec x}\chi(t,\vec x).
\end{aligned}
\tag{2}
\]

Here `chi=chi^E+chi^B=gamma(F^j) lambda^j` is the original complete
current source. The plaquette sum in (2) contains all `6N^4`
plaquettes. The expectation is the original normalized signed
Haar/Berezin integral, with its original Majorana orientation and
temporal antiperiodicity. It is never replaced by an absolute-source
probability law. Its partition is strictly positive on (1), and the
actual complete current satisfies

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2>0.
\tag{3}
\]

Equation (3) is inherited from the complete source theorem and its
exact kinetic placement. Both original thermal arcs and both coherent
orders remain. In particular its square is formed after adding the
electric and magnetic currents.

## 2. The exact full-current Haar eigenvalue

The fundamental and adjoint generator identities are

\[
\sum_j T_j^2=-\frac34I_2,
\qquad
\sum_j\operatorname{ad}(T_j)^2=-2I_3.
\tag{4}
\]

Every oriented original clover plaquette has four distinct links on
(1). A positive occurrence differentiates as `T_j U_e`; a negative
occurrence differentiates as `-U_e^(-1) T_j`. Differentiating the
same occurrence twice and summing j therefore gives `-3/4` times
the original ordered plaquette word, in either orientation. All
other links and their order are untouched. Thus, term by term in
the full clover and before any Clifford or color contraction,

\[
\sum_{e,j}X_{e,j}^2 F_{\mu\nu}(x)=-3F_{\mu\nu}(x),
\qquad
\sum_{e,j}X_{e,j}^2\chi_a(x)=-3\chi_a(x).
\tag{5}
\]

There is no plaquette-independent constant in the SU(2) curvature
`(U_p-U_p^(-1))/8`; both words separately have the eigenvalue in
(5). The original four-spinor source is retained in (5).

The link support of a clover source at time zero lies in the time
band `{-1,0,1}` modulo N. At time t it lies in `{t-1,t,t+1}`.
These bands are disjoint because `t>=12` and `N-t=2t>=24`.
The statement holds for every spatial point in the full timeslice
sum, and includes every temporal clover leaf. Consequently each
link derivative acts on at most one of the two separated sources:

\[
\sum_{e,j}(X_{e,j}\chi_t)
                  (X_{e,j}\chi(0)^T)=0.
\tag{6}
\]

The full second-order product rule and (5)--(6) give

\[
\sum_{e,j}X_{e,j}^2
  [\chi_t\chi(0)^T]
=-6\chi_t\chi(0)^T.
\tag{7}
\]

All four products `EE`, `EB`, `BE` and `BB` occur in (7). Their
coefficients have not been estimated separately or discarded.

## 3. Exact connected pairing, including the full fermion score

The complete action is even in the original Grassmann variables.
All its Haar derivatives are even and commute as Grassmann elements.
The ordinary derivative rule therefore applies coefficientwise:

\[
\sum_{e,j}X_{e,j}^2e^{-S_{\mathrm{total}}}
=\left\{\sum_{e,j}
\left[(X_{e,j}S_{\mathrm{total}})^2
                 -X_{e,j}^2 S_{\mathrm{total}}\right]\right\}
e^{-S_{\mathrm{total}}}.
\tag{8}
\]

Two integrations by parts on each full compact Haar factor have
positive combined sign. Apply them before the finite Berezin
integration. Equations (7)--(8) give the full spinor-matrix identity

\[
\left\langle\chi_t\chi(0)^T
\sum_{e,j}\left[(X_{e,j}S_{\mathrm{total}})^2
                       -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m
=-6\langle\chi_t\chi(0)^T\rangle_m.
\tag{9}
\]

The insertion is even, so its placement to the right of the ordered
two-current source produces no Grassmann sign. The same calculation
without either current gives

\[
\left\langle\sum_{e,j}
\left[(X_{e,j}S_{\mathrm{total}})^2
                 -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m=0.
\tag{10}
\]

Consequently the explicitly connected, actual-current-relative
pairing is exactly

\[
\begin{aligned}
&\frac{\ell_2\!\left(
\left\langle\chi_t\chi(0)^T
\sum_{e,j}\left[(X_{e,j}S_{\mathrm{total}})^2
                   -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m\right)}{c_2(t)}\\
&\quad-
\left\langle\sum_{e,j}
\left[(X_{e,j}S_{\mathrm{total}})^2
                 -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m
=-6.
\end{aligned}
\tag{11}
\]

Here connected means exactly the displayed subtraction of the
vacuum expectation. No assertion about positivity of either
score square under the signed source is used. One integration by
parts also gives both complete derivative placements separately:

\[
\begin{aligned}
&\sum_{e,j}\left\langle
(X_{e,j}\chi_t)\chi(0)^T
(X_{e,j}S_{\mathrm{total}})\right\rangle_m
=-3\langle\chi_t\chi(0)^T\rangle_m,\\
&\sum_{e,j}\left\langle
\chi_t(X_{e,j}\chi(0)^T)
(X_{e,j}S_{\mathrm{total}})\right\rangle_m
=-3\langle\chi_t\chi(0)^T\rangle_m.
\end{aligned}
\tag{11a}
\]

The source-cross derivative is zero by (6), and each one-current
second derivative is exactly (5). Moreover
`<X_(e,j) S_total>_m=0` on each complete Haar factor, so both
pairings in (11a) already have their connected value. The original
fermion score in (13) stays in both formulas. At the displayed
normalization the precise modulus and running-coupling value are

\[
\left|
\frac{1}{\beta^2}
\frac{\ell_2\!\left(
\left\langle\chi_t\chi(0)^T
\sum_{e,j}\left[(X_{e,j}S_{\mathrm{total}})^2
                   -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m\right)}{c_2(t)}
\right|
=\frac6{\beta^2},
\qquad
\left.\frac6{\beta^2}\right|_{\beta=4\log N}
=\frac3{8(\log N)^2}\longrightarrow0.
\tag{12}
\]

The insertion in (12) is the full displayed four-dimensional
score-square-minus-Hessian insertion. The factor `beta^(-2)`
does not identify it with the native electric remainder. Equation
(11), rather than this choice of normalization, is the primary
exact signed statement.

## 4. Complete expansion of the score and Hessian

For every original link and color, the full score is

\[
X_{e,j}S_{\mathrm{total}}
=\beta X_{e,j}\!\sum_p
\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC(X_{e,j}D_W(m))\lambda.
\tag{13}
\]

Equation (4) and the four distinct fundamental links of every
plaquette imply

\[
\sum_{e,j}X_{e,j}^2
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
=3\left[6N^4-
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right].
\tag{14}
\]

Every forward and backward Wilson hop contains one adjoint link.
Its second Haar derivative is minus twice the same full hop,
with its spin matrix and temporal seam sign fixed. Thus

\[
\begin{aligned}
\sum_{e,j}X_{e,j}^2D_W(m)
&=\sum_{\mu=0}^3
\left[(1-\gamma_\mu)T_\mu
             +(1+\gamma_\mu)T_\mu^\dagger\right]\\
&=2\left[(m+4)I-D_W(m)\right],\\
\sum_{e,j}X_{e,j}^2S_{\mathrm{total}}
&=3\beta\left[6N^4-
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
+\lambda^TC\left[(m+4)I-D_W(m)\right]\lambda.
\end{aligned}
\tag{15}
\]

Therefore the exact entire insertion in (9)--(12), before any
expectation is taken, is

\[
\begin{aligned}
&\beta^2\sum_{e,j}
\left[X_{e,j}\!\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]^2\\
&-3\beta\left[6N^4-
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]\\
&+\beta\sum_{e,j}
\left[X_{e,j}\!\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
 \left[\lambda^TC(X_{e,j}D_W(m))\lambda\right]\\
&+\frac14\sum_{e,j}
 \left[\lambda^TC(X_{e,j}D_W(m))\lambda\right]^2
-\lambda^TC\left[(m+4)I-D_W(m)\right]\lambda.
\end{aligned}
\tag{16}
\]

The mixed score term and the quartic fermion term in (16) both
remain. After multiplication by the two-current source, these
are respectively complete four- and six-gluino insertions. The
last term is the full hopping Hessian, not a bare mass response.
No inverse Dirac matrix is used, so the identity also holds on
all original kernel strata and across zero bare mass.

The complete source map sends these joint source coefficients
to their full marked operators, with their contacts. Mapping
separately and multiplying only selected marks would not be
the identity proved here.

## 5. Electric refinement with both interference orders retained

Restrict only the *sum of differential operations* to the original
temporal links `e=(x,0)`. No link, field or current is removed from
the expectation. An electric clover has exactly two temporal
links, while a magnetic clover has none. Therefore

\[
\sum_{e=(x,0),j}X_{e,j}^2\chi_a^E
=-\frac32\chi_a^E,
\qquad
\sum_{e=(x,0),j}X_{e,j}^2\chi_a^B=0.
\tag{17}
\]

The same separated-support proof gives

\[
\begin{aligned}
&\left\langle\chi_t\chi(0)^T
\sum_{e=(x,0),j}
\left[(X_{e,j}S_{\mathrm{total}})^2
                    -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m\\
&\quad=-\frac32\left\langle
\chi_t^E\chi(0)^T+\chi_t\chi^E(0)^T
\right\rangle_m .
\end{aligned}
\tag{18}
\]

The vacuum expectation of the temporal insertion is again zero.
In (18) the coefficients of `EE`, `EB`, `BE`, `BB` are exactly
`-3,-3/2,-3/2,0`. Both electric/magnetic interference terms
therefore remain explicitly. The right side is not replaced by
an electric norm or by the complete norm alone.

For clarity, the full temporal Hessian in (18) is

\[
\begin{aligned}
\sum_{e=(x,0),j}X_{e,j}^2S_{\mathrm{total}}
={}&\frac{3\beta}{2}
\sum_{p\text{ in a }(0,i)\text{ plane}}
\frac12\operatorname{tr}_{\mathbf2}U_p\\
&+\frac12\lambda^TC
\left[(1-\gamma_0)T_0
             +(1+\gamma_0)T_0^\dagger\right]\lambda.
\end{aligned}
\tag{19}
\]

The score square in (18) still has all three terms obtained
by squaring (13), for every temporal link. In particular its
fermion hopping derivative and its quartic square are present.

The inherited adjoint relation applies to each complete electric
and magnetic mark separately [7, section 2, equations (6), (8)--(9)].
With precisely the arcs in (3), real polarization
therefore gives the actual normalized scalar form of (18):

\[
\begin{aligned}
&\frac{\ell_2\!\left(
\left\langle\chi_t\chi(0)^T
\sum_{e=(x,0),j}
\left[(X_{e,j}S_{\mathrm{total}})^2
                    -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m\right)}{c_2(t)}\\
&\quad=-\frac{3\operatorname{Re}\displaystyle\sum_a
\left\langle
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2},
T^{(t-2)/2}T_{\chi_a^E}T^{(N-t-2)/2}
\right\rangle_2}{N^3Z_Nc_2(t)}.
\end{aligned}
\tag{20}
\]

No sign of (20) is inferred from (3). The complete electric/current
pairing is not a squared norm because the first current is the
electric-plus-magnetic current. An independent estimate of that
interference remains necessary for a sign claim.

## 6. Exact bridge to the full beta-response identity

The physical beta derivative already proved at the input pin is

\[
\begin{aligned}
\partial_\beta\log c_2(t)
={}&-\frac{\ell_2\!\left(
\left\langle\chi_t\chi(0)^T
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
\right\rangle_m\right)}{c_2(t)}\\
&+\left\langle
\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
\right\rangle_m.
\end{aligned}
\tag{21}
\]

Substitute (16) into (11). The constant `6N^4` cancels in the
connected subtraction. The remaining gauge Hessian contribution
is exactly `-3 beta partial_beta log c_2(t)`. It follows that
the connected pairing of the sum of the first, third, fourth and
fifth lines of (16), divided by `beta^2 c_2(t)` with its matching
vacuum subtraction, equals

\[
\frac3\beta\,\partial_\beta\log c_2(t)-\frac6{\beta^2}.
\tag{22}
\]

Equation (22) keeps the complete gauge-force square, mixed
gauge/fermion score, quartic fermion score, and fermion hopping
Hessian together. It gives no sign to the individual terms.
The physical beta response includes every kinetic bond, the
spatial potential, both marked-current boundary half-powers,
both original arcs and the partition response, exactly as in
the input proof. None may be removed when (22) is expressed
through transfer operators.

## 7. Native remainder and acceptance boundary

The native remainder has the ordered one-bond kinetic score
`partial_beta^(e) log K - (partial_beta log lambda_0) I`, the
complete one-density source between it and its Haar derivative,
and both incoming/outgoing orders. Equations (11)--(22) concern
the original four-dimensional full-action Haar score instead.
The latter contains the original fermion hopping derivative,
all four- and six-gluino source terms, and its full action
Hessian. These two insertions have not been identified.

In particular, the temporal restriction in (18) does not make
the right side a positive current weight: it retains both mixed
electric/magnetic pairings. The exact global value minus six
cannot be assigned to the native score/source/Haar word in the
ordered electric remainder. Its additional source and arc
terms still require a direct comparison or a sufficient signed
Ward-pairing bound. No individual colored Haar generator was
moved cyclically in a physical trace; all integrations by parts
were on the original complete product Haar integral.

Thus the pointwise relative estimate (12) is a proved estimate
for the explicitly displayed complete connected insertion.
It does not supply the requested native-remainder estimate,
either physical numerator sign, or an admissible original
mass sequence with nonzero determinant and vanishing N-scaled
mass residual. No additional completion credit is claimed.

## Exact inputs and finite verification

All following paths are at the scientific input commit above:

1. `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (1)--(5), (15)--(22): original full gauge action,
   clover, Wilson matrix, full sources, Haar derivative and signed
   finite Ward measure.
2. `b08_ordered_current_20261129/physical/inputs/original_condition.md`,
   sections 1--2: original separated source and spinor readout.
3. `b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md`,
   equations (7)--(16): both exact arcs, full interference and
   physical beta response.
4. `b08_relative_ordered_20261129/symbol/complete_ordered_source_tangent.md`,
   equations (7)--(10): the distinct native ordered remainder
   and the scope of its still-open comparison.
5. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1)--(2), with the complete kinetic placement:
   original electric/magnetic adjoints and coherent orders.
6. `b08_weighted_current_20261129/ward/complete_defect_cancellation.md`:
   earlier full Ward-defect cancellation, retained as prior work
   and not counted again by this note.
7. `b08_ordered_current_20261129/physical/inputs/physical_current_discrete_wronskian.md`,
   section 2, equations (6), (8)--(9): separate electric and magnetic
   reflected adjoints and their complete two-step transfer lift.

`verify_complete_connected_haar_pairing.py` checks exact fundamental
and adjoint Casimirs, both link orientations, all original clover
paths and directional counts, separated temporal support for even
and odd original periods, and the complete even-score algebra and
interference coefficients. These finite checks verify their stated
algebraic operations. The written compact-integration proof supplies
the arbitrary-period identities. The full interacting `N=36`
integral and any formal proof-kernel verification are not executed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_haar`, with
the disclosed `/root` coanalysis.
