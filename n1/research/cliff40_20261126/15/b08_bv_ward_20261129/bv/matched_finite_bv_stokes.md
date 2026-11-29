# The original thermal Wilson–Majorana Ward identity as a finite BV defect coefficient

Author: ChatGPT, GPT-6 Astra Pro, internal agent `bv_match_36`. Date: 29 November 2026.
Input: PR #219, commit `cf04f3e55e27f4948e592b68417876e33a29ad59`.
Scope: exact finite-regulator method theorem; no new mass-tuning credit.

The original fields, integration domain and oriented measure are unchanged:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N,
\]
\[
S_{\rm total}=S_W/g^2+\tfrac12\lambda^TCD_W(m)\lambda,
\qquad dU\,d_C\lambda=dU\,d\lambda/\operatorname{Pf}(C).
\]

All links are periodic. The original Majorana field and the local commuting
supersymmetry spinor parameter are antiperiodic in time. Every clover leaf,
every source output, all color and spatial positions, the complete signed
Pfaffian and the original point probe \(\chi(0)\) are retained. The statements
hold at the displayed running coupling without a weak-coupling expansion.
They do not provide a uniform estimate at that coupling.

## 1. A global BV operator with the Haar frame correction

Only auxiliary BV variables are added. In a field coordinate chart write
\(z^A\) for all original field coordinates and \(\epsilon_A\) for their
parities. Thus a link coordinate is even and a Majorana coordinate is odd.
The corresponding antifield \(z_A^*\) has parity \(\epsilon_A+1\). All
derivatives below are left derivatives. The original Haar/Berezin density
in this chart is denoted by \(\rho(z)\,Dz\), including the constant oriented
normalization \(1/\operatorname{Pf}(C)\). Define

\[
\Delta_\rho F
=\sum_A(-1)^{\epsilon_A}\rho^{-1}
 \frac{\partial^L}{\partial z^A}
 \left(\rho\frac{\partial^L F}{\partial z_A^*}\right),
\tag{1}
\]
\[
(F,G)=(-1)^{|F|}
\{\Delta_\rho(FG)-(\Delta_\rho F)G
                         -(-1)^{|F|}F\Delta_\rho G\}.
\tag{2}
\]

This convention gives \((z^A,z_B^*)=\delta^A_B\). The construction is on
the odd cotangent bundle of the entire original field space. Antifields
transform by the cotangent rule on chart overlaps. Identification with
polyvector densities gives the coordinate invariant divergence operator;
on functions it is zero, on a vector density it is its ordinary
superdivergence, and the product rule (2) determines it on all polynomial
fiber degrees. Consequently the local formulas (1) agree on overlaps.
Equivalently, in each chart

\[
\Delta_\rho=\rho^{-1}\Delta_1\rho,
\qquad \Delta_1^2=0,
\qquad \Delta_\rho^2=0.
\tag{3}
\]

The coordinate independence also follows from the canonical transformation
law of the density-induced semidensity on the odd cotangent bundle. No
global coordinate chart on \(SU(2)\) is asserted.

Here is the full operator in the repository's actual link frame. Denote
the odd fiber coordinates paired with \(X_{e,a}\) by \(U_{e,a}^*\), and
the even Majorana antifields by \(\lambda_x^{*a}\). The derivative
\(X_{e,a}f(U)=\left.\partial_s f(e^{sT_a}U_e)\right|_{s=0}\) satisfies

\[
[X_{e,a},X_{e,b}]
=-\sum_c(\operatorname{ad}T_a)^{cb}X_{e,c}.
\tag{4}
\]

Indeed its action on \(U_e\) is
\(T_bT_aU_e-T_aT_bU_e=-[T_a,T_b]U_e\). With derivatives in the
displayed order, (1) becomes

\[
\begin{aligned}
\Delta_\rho={}&\sum_{e,a}X_{e,a}\frac{\partial^L}{\partial U_{e,a}^*}
 +\frac12\sum_{e,a,b,c}(\operatorname{ad}T_a)^{cb}U_{e,c}^*
       \frac{\partial^L}{\partial U_{e,a}^*}
       \frac{\partial^L}{\partial U_{e,b}^*}\\
 &-\sum_{x,a}\frac{\partial^L}{\partial\lambda_x^a}
                  \mathbin{\cdot}\frac{\partial}{\partial\lambda_x^{*a}}.
\end{aligned}
\tag{5}
\]

The dot sums all four original spinor positions. The link frame has zero
Haar divergence. In particular
\((U_{e,a}^*,U_{e,b}^*)=\sum_c(\operatorname{ad}T_a)^{cb}U_{e,c}^*\).
The second term in (5) cannot be dropped on higher antifield degrees.
For example,
\(\Delta_\rho(U_{e,a}^*U_{e,b}^*)
=-\sum_c(\operatorname{ad}T_a)^{cb}U_{e,c}^*\).
These identities also fix the sign of (5) without a frame convention
being left implicit.

## 2. The original odd variation and its complete divergence

The commuting spinor \(\xi(x)\) is the original local parameter, periodic
in space and antiperiodic in time. It is an external formal ghost here:
operator (1) pairs only the original fields and their antifields; no
\(\xi\) antifield or ghost-sector Laplacian is added. The odd derivation
is exactly CW(15):

\[
\begin{aligned}
Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
v_{x\mu}^a&=\frac g2\left[
\lambda_x^{aT}C\gamma_\mu\xi_x+
(\operatorname{Ad}U_{x\mu})^{ab}
               \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
Q_\xi\lambda_x^a&=-g^{-1}\gamma(F_x^a)\xi_x.
\end{aligned}
\tag{6}
\]

Both spinor factors in each endpoint term change sign across the temporal
seam. Hence \(v\) is periodic, whereas \(Q_\xi\lambda\) is
antiperiodic. A nonzero constant global \(\xi\) is not used.

For this odd derivation the divergence in field coordinates is
\(\rho^{-1}\sum_A\partial^L_{z^A}(\rho Q_\xi z^A)\), with a plus
sign on the odd coordinates as well. Explicitly,

\[
\begin{aligned}
\sum_aX_{(x,\mu),a}v_{x\mu}^a
&=\frac g2\sum_{a,b,c}
 (\operatorname{ad}T_a)^{ac}(\operatorname{Ad}U_{x\mu})^{cb}
 \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}=0,\\
\sum_{x,a}\frac{\partial^L}{\partial\lambda_x^a}
               \mathbin{\cdot}Q_\xi\lambda_x^a&=0.
\end{aligned}
\tag{7}
\]

The first equality uses \((\operatorname{ad}T_a)^{ac}=0\) for every
\(a,c\); the second uses the absence of \(\lambda\) in the shift in
(6). The untransported endpoint has zero link derivative separately.
Thus \(\operatorname{div}_\rho Q_\xi=0\), without a determinant
cancellation or a gauge fixing.

Define the even, antifield-linear Hamiltonian

\[
H_\xi=\sum_{e,a}U_{e,a}^*v_e^a
       -\sum_{x,a}(\lambda_x^{*a})^TQ_\xi\lambda_x^a
       =\sum_A(-1)^{\epsilon_A}z_A^*Q_\xi z^A.
\tag{8}
\]

The relative minus sign in (8) is necessary with the left-derivative
convention (1):

\[
(H_\xi,F)=Q_\xi F,\qquad
\Delta_\rho H_\xi=\operatorname{div}_\rho Q_\xi=0
\tag{9}
\]

for every original field polynomial \(F\). The frame term in (5)
vanishes on (8) only because (8) is antifield-linear.

## 3. Even source convention and the matched coefficient

The external spinor sources \(J\) and \(\eta\) are odd and stand to
the left. They are held fixed by \(Q_\xi\). The probe is the original
\(\chi(0)\). The sink \(\Phi_t\) is any one of the original odd
insertions \((\partial_0^cS_0)_t\), \((\partial_0^cT_0)_t\),
\(\chi_t\), or \(B_{0,t}\), with all output positions. The exponent

\[
-S_{\rm total}+J^T\Phi_t+\eta^T\chi(0)+H_\xi
\tag{10}
\]

is even. Its source convention gives

\[
[J_\alpha\eta_\beta]
 e^{J^T\Phi_t+\eta^T\chi(0)}
=-\Phi_{t,\alpha}\chi_\beta(0).
\tag{11}
\]

Here brackets mean the coefficient with the displayed external-source
order. The minus sign follows by moving \(\eta_\beta\) past the odd
sink; it is not a sign choice for the physical correlator. In particular
the physical ordered two-source amplitude is minus this coefficient.
The same convention gives

\[
Q_\xi(J^T\Phi_t)=-J^TQ_\xi\Phi_t,\qquad
Q_\xi(\eta^T\chi(0))=-\eta^TQ_\xi\chi(0).
\tag{12}
\]

Apply (1) to the exponential in (10). The exact result is

\[
\begin{aligned}
\Delta_\rho e^{-S_{\rm total}+J^T\Phi_t+\eta^T\chi(0)+H_\xi}
={}&e^{-S_{\rm total}+J^T\Phi_t+\eta^T\chi(0)+H_\xi}\\
&\times\left[-Q_\xi S_{\rm total}
 -J^TQ_\xi\Phi_t-\eta^TQ_\xi\chi(0)
 +\tfrac12(H_\xi,H_\xi)\right].
\end{aligned}
\tag{13}
\]

The bracket term is antifield-linear and quadratic in \(\xi\), so it
does not enter the first \(\xi\) coefficient at zero antifields. It is
retained in (13); its vanishing is not assumed. At zero antifields and
\(J=0\), the coefficient linear in \(\eta_\beta\) and \(\xi\) is
exactly

\[
\boxed{
e^{-S_{\rm total}}
\left[(Q_\xi S_{\rm total})\chi_\beta(0)
                         -Q_\xi\chi_\beta(0)\right].}
\tag{14}
\]

For completeness the coefficient with ordered \(J_\alpha\eta_\beta\)
is

\[
e^{-S_{\rm total}}\left[
(Q_\xi S_{\rm total})\Phi_{t,\alpha}\chi_\beta(0)
 -(Q_\xi\Phi_{t,\alpha})\chi_\beta(0)
 +\Phi_{t,\alpha}Q_\xi\chi_\beta(0)\right].
\tag{15}
\]

Thus neither sink nor probe insertion contacts have been omitted. Every
even-degree, odd-degree and cubic insertion is treated by the same
graded product rule; (15) is the direct Ward identity for the ordered
even insertion \(\Phi_t\chi(0)\).

At zero antifields, the integral of a BV Laplacian vanishes. In chart
form this is ordinary divergence integration; in (5) the Haar derivatives
integrate to zero on each compact link, the remaining Berezin derivatives
integrate to zero, and the explicit frame term contains an antifield.
No boundary collar is introduced. Therefore (14) proves, before division
by the physical partition function,

\[
\int dU\,d_C\lambda\,e^{-S_{\rm total}}
[(Q_\xi S_{\rm total})\chi_\beta(0)-Q_\xi\chi_\beta(0)]=0.
\tag{16}
\]

This is exactly the original ordered Haar/Berezin Ward identity.

## 4. The full action, cubic source term and the original separated cut

The graded Majorana variation has the original sign

\[
Q_\xi\tfrac12\lambda^TCD_W\lambda
 =(Q_\xi\lambda)^TCD_W\lambda
 -\tfrac12\lambda^TC(Q_\xi D_W)\lambda.
\tag{17}
\]

Moving the odd link variation in \(Q_\xi D_W\) to the left gives the
point-split cubic term with a plus sign. The complete action variation
in (14), not a quadratic replacement, is

\[
\begin{aligned}
Q_\xi S_{\rm total}
={}&\frac1g\sum_x\xi_x^TC
 [-\gamma^\mu E_\mu^a\lambda^a+\gamma(F^a)(D_W\lambda)^a](x)\\
&+\frac g4\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(
 X_{(x,\mu),a}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
 X_{(x-\mu,\mu),b}D_W\right)\lambda\right]\\
={}&\frac1g\sum_x\xi_x^TC
 \left[\sum_\mu\partial_\mu^cS_\mu+B_0+m\chi\right](x).
\end{aligned}
\tag{18}
\]

Every original forward and inverse hopping derivative, spin matrix and
antiperiodic seam factor in (18) stays in place. A coincident Fierz
identity cannot delete its point-split cubic term. After multiplication
by the original odd probe, its contribution is a complete four-gluino
Pfaffian-minor family, including singular physical matrices.

Before imposing separation the actual probe contact is

\[
Q_\xi\chi(0)=\sum_a\gamma(Q_\xi F^a(0))\lambda^a(0)
 -g^{-1}\sum_a\gamma(F^a(0))\gamma(F^a(0))\xi_0.
\tag{19}
\]

For each clover plaquette the exact curvature derivative is

\[
Q_\xi F_{\rho\sigma}(0)
=\frac18\sum_{p\in\mathrm{clover}_{\rho\sigma}(0)}
 \left[Q_\xi U_p+U_p^{-1}(Q_\xi U_p)U_p^{-1}\right].
\tag{20}
\]

Inside every ordered word, a positive occurrence \(U_e\) is replaced
by \(v_eU_e\), and a negative occurrence \(U_e^{-1}\) by
\(-U_e^{-1}v_e\), with its complete prefix and suffix. Equations
(19)–(20) retain all clover and probe-field contacts.

Now choose the original local parameter supported on the entire slice
\(t=N/3\), constant across that spatial slice but still with all four
free spinor positions. Its antiperiodic continuation is understood.
The probe clover has endpoints on slices \(N-1,0,1\), whereas (6)
changes only the Majorana field on slice \(t\) and links incident on
that slice. Since \(N\ge36\), every term in (19)–(20) is zero for
this parameter. This is a support calculation, after retaining the
contacts; it is not a general assertion that source contacts vanish.

The spatial central differences telescope. Temporal summation by parts
uses the same antiperiodic continuation on \(\xi\) and \(S_0\):

\[
\sum_x\xi_x^TC(\partial_0^cS_0)(x)
=-\sum_x(\partial_0^c\xi_x)^TC S_0(x).
\tag{21}
\]

For the support just specified this gives the original centered
timeslice difference, without crossing the seam. Inserting (18) in
(16), and using invertibility of the original \(C\), proves the full
spinor matrix equality

\[
\left\langle
[(\partial_0^cS_0)_t+B_{0,t}+m\chi_t]_{\alpha}
                              \chi_\beta(0)\right\rangle_m=0.
\tag{22}
\]

Apply exactly the original two scalar readouts,
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\) and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
No source output has been removed before the readout. Equation (22) is

\[
\boxed{s_i+b_i+m c_i=0,\qquad i=1,2.}
\tag{23}
\]

The original transfer representation, when used to evaluate the same
coefficient, retains its ordered-product minus sign and both arcs:

\[
\mathcal G^\chi_{\alpha\beta}(t)
=-\frac1{N^3Z_N}\operatorname{Tr}_{\rm physical}
 [T^{N-t-2}T_{\chi_\beta}T^{t-2}T_{\chi_\alpha}].
\tag{24}
\]

For the actual \(N=36\) check, \(t=12\) and the unmarked arc lengths
are exactly \(22\) and \(10\); the two marks contain four further
steps, giving \(22+10+4=36\). Neighboring current times use their own
original arcs. The proof never folds the two arcs into one history.
Products in the physical numerator and determinant remain products of
two independent complete gauge integrations.

## 5. Pfaffian, response and normalization contacts

For any ordered physical insertion \(O\), exact Berezin integration
is a sum of signed complementary Pfaffian minors of the full
\(CD_W\). In particular the separated two-source functions in (22)
have degree two, and the cubic part of \(B_0\) adds degree four.
There is no use of \(D_W^{-1}\) at a kernel point. Differentiating a
source-bearing integral before the Berezin integral gives all of

\[
X\!\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}O
=\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
 \left[XO-\tfrac12\lambda^TC(XD_W)\lambda\,O\right],
\tag{25}
\]
\[
\partial_m\langle O\rangle_m
=\langle\partial_m O\rangle_m
 -\langle O\Sigma\rangle_m+\langle O\rangle_m\langle\Sigma\rangle_m,
\qquad\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x,
\tag{26}
\]
\[
\partial_\beta\langle O\rangle
=\langle\partial_\beta O\rangle
 -\tfrac14\langle OS_W\rangle
 +\tfrac14\langle O\rangle\langle S_W\rangle.
\tag{27}
\]

Equation (25) is polynomial across every physical kernel stratum.
Equations (26)–(27) include the physical normalization contacts. The
cubic coefficient \(g^2/4=1/\beta\) has derivative
\(-1/\beta^2\); it is included in \(\partial_\beta O\) when
\(O\) contains \(B_0\). The source signs in (11)–(15) commute with
these differentiations because the external sources are fixed.

The exact compatible blocking calculation is given separately in the
same packet. Its pushforward is the unnormalized density in (10),
coefficient by coefficient. It must retain the conditional fine
contraction, all uncontracted source means, the fine Pfaffian and all
remaining complete minors. The polynomial identities (14)–(16),
(25) apply before every physical inverse or logarithm could be invoked.

## 6. What the defect pilot does and does not close

With the physical action, density and original \(Q_\xi\) fixed,
the first ghost coefficient at zero antifields and zero sources is

\[
\left.\Delta_\rho e^{-S_{\rm total}+H_\xi}\right|_{*=0}
=-e^{-S_{\rm total}}Q_\xi S_{\rm total}.
\tag{28}
\]

It is the full, generally nonzero Wilson breaking (18), not a quantum
master equation equal to zero. For operator (1), with external \(\xi\),
terms of ghost degree at least two
cannot cancel its first ghost coefficient. Terms of antifield degree
at least two at the same ghost degree remain of positive antifield
degree after one BV Laplacian and cannot cancel (28). The bracket
\(\tfrac12(H_\xi,H_\xi)\) in (13) additionally records the unresolved
finite transformation square through
\((\tfrac12(H_\xi,H_\xi),F)=Q_\xi^2F\).

A larger ghost phase space could supply new divergence coefficients;
that would require new finite ghost data, not a cancellation already
present in this pilot. A claim of an exact finite quantum master equation would therefore
require specified additional data: a symmetry deformation, density
change, or extra spurion sector with a proved compatible reduction to
this original Wilson measure, as well as its complete higher-ghost,
gauge and antifield algebra. None is supplied by relabeling (16).
Native periodic or vacuum-germ BV constructions do not provide these
missing data for this global antiperiodic Wilson measure.

Stokes sets the integral of (14) to zero at **every** admissible bare
mass. It neither sets the physical breaking pointwise to zero nor
selects a mass. Indeed (23) yields exactly the existing numerator:

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2
=\widehat b_1\widehat\tau_2-\widehat b_2\widehat\tau_1
 +m\widehat\delta,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
                         \widehat c_2\widehat\tau_1.
\tag{29}
\]

The hats are the original unnormalized amplitudes, each containing its
own complete gauge integral. No signed center for \(P\), lower bound
for \(|\widehat\delta|\), or regular small residual at the prescribed
coupling has been produced by (29). In particular no sequence
\(m_N\in[-1/2592,1/2592]\) with
\(\delta_N(m_N)\ne0\) and \(N\mathfrak m_N(m_N)\to0\) follows.
The reviewed score remains 40.44.

## 7. Exact verifier and source provenance

`verify_matched_finite_bv_stokes.py` checks the BV signs with an
independent exterior-algebra implementation, the nonholonomic operator
on exact SU(2) quaternion polynomial functions, the divergence of the
actual transported endpoint coefficient, the full two-source signs and
cubic action variation, and antiperiodic summation by parts and cut
support at the actual period 36. These are exact algebra and support
checks. They do not evaluate the \(N=36\) physical gauge integral.
There are eleven scientific method groups and one separate input-byte
provenance group; source hashing is not counted as a scientific test.

Pinned original inputs are copied under `inputs/`; their Git blob
identities and SHA-256 hashes are recorded in `source_provenance.json`.
`current_and_ward.md` supplies CW(15)–(22); `original_condition.md`
supplies the actual probe, scalar readouts and acceptance condition;
`physical_current_discrete_wronskian.md` supplies the complete ordered
trace (24); `source_link_derivative.md` supplies the kernel-stratum
Pfaffian-minor contact identity. The full cubic strip identity in
`full_ward_defect_adjoint.md` is retained only in its stated integrated
scope. No result from PR #220 is used as a premise of this proof.
