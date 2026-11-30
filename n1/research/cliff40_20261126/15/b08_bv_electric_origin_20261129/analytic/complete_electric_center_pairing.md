# Exact center pairing of the complete original electric responses

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/current_margin_audit`. Input: PR #231,
`a00e789ab1062eeca85dc33fa8f1c42cccb71fce`, tree
`dd2d335aa89241f018e3f607e496b88f7d113a50`.

**Actual-source result, without an origin-exclusion claim.** A center
change of the original links reverses both complete electric response
polynomials. Exact pairing under that change removes a positive
semidefinite part of their inherited character-error Gram. Its first
diagonal entry is strictly reduced at every admitted mass and period.
The same link change excludes a pointwise nonnegative separating
combination of these original sources. It does not exclude a positive
integrated combination produced by their actual signed correlations.
No physical electric center, numerator endpoint, determinant margin or
admissible tuned mass is evaluated here.

The author found the link change and proposed the source-sensitive
error pairing. `/root` independently derived the two-square identity
and requested a test of strictness; the author supplied the probe
argument and identity-link bound in section 5, which `/root` checked
analytically. Distinct final-byte review is recorded separately. These
are internal AI contributions, not external human refereeing.

## 1. One exact change of the original links

Keep the prescribed parameters and cutoff:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,\qquad
J=\lceil64\log N\rceil-2.
\tag{1}
\]

Multiply every spatial link on exactly two time slices by the central
matrix \(-I_2\):

\[
U_{(u,\vec x),i}\longmapsto
\begin{cases}
-U_{(u,\vec x),i},&u=t-1\text{ or }u=t+1,\quad i=1,2,3,\\
 U_{(u,\vec x),i},&\text{otherwise}.
\end{cases}
\qquad U_{(u,\vec x),0}\longmapsto U_{(u,\vec x),0}.
\tag{2}
\]

Every spatial site is included. This is an involutive, measure-preserving
substitution in the full product Haar integral. Evaluation bars below
mean precisely substitution (2) into the existing expression. They do
not denote another physical gauge history.

A temporal plaquette across the cut between \(u\) and \(u+1\) contains
one spatial link from each slice. It changes sign exactly at the four
cuts \(u=t-2,t-1,t,t+1\). Each cut contains \(3N^3\) original temporal
plaquettes. Thus (2) changes \(6N^3\) links and exactly \(12N^3\)
plaquettes. All spatial plaquettes are unchanged: all four of their
spatial links lie on the same slice and supply four identical central
signs. Every temporal link and every temporal spin-structure sign is
unchanged.

For the four original clover paths based at time \(u\), the future
pair crosses the cut \((u,u+1)\), and the past pair crosses
\((u-1,u)\). At each of \(u=t-1,t+1\), both cuts change sign.
The inverse of a negated plaquette is its negated inverse. Consequently
all four terms in the original clover curvature reverse together:

\[
\left.F_{0i}(t-1,\vec x)\right|_{(2)}=-F_{0i}(t-1,\vec x),
\qquad
\left.F_{0i}(t+1,\vec x)\right|_{(2)}=-F_{0i}(t+1,\vec x).
\tag{3}
\]

The full probe at slice zero, including both electric half-clovers,
is unaffected, since its cuts are \((N-1,0)\) and \((0,1)\).
These are disjoint from the four cuts above. The inequalities
\(t\ge12\) and \(N-t\ge24\) hold for both odd and even admitted
periods.

Every Wilson hopping matrix uses the original adjoint transport. The
exact identity \(\operatorname{Ad}(-U)=\operatorname{Ad}(U)\) leaves
the entire \(D_W(m)\), the canonical action, and every Pfaffian
polynomial unchanged. This includes all singular retained charts;
no inverse Dirac matrix is used. The original full spinor contractions
and the signs in the centered difference therefore give

\[
\boxed{
\left.\widehat\tau_i(U,m)\right|_{(2)}
=-\widehat\tau_i(U,m),\qquad i=1,2.}
\tag{4}
\]

Here the two polynomials are exactly those of
[the original condition](inputs/original_condition.md): the sink is
\((T_0(t+1)-T_0(t-1))/2\), with the complete original
\(T_0=\gamma_0\chi^E\), and the probe remains
\(\chi(0)=\chi^E(0)+\chi^B(0)\). No spinor output, clover leaf,
fermion coefficient or source contribution has been removed.

## 2. The physical center retains an explicitly signed weight

For a positive-oriented elementary plaquette, retain the existing
\(x_p=\operatorname{tr}_{\mathbf2}(U_p)/2\). In the next formula,
\(\mathrm{temporal}(u,u+1)\) means the full set of original
\(3N^3\) temporal plaquettes across that time cut. Exact averaging
of the original integral and its substitution (2) yields

\[
\boxed{\begin{aligned}
\widehat\tau_i(m)=\int dU\;&
\exp\!\left[-\beta_N\left(6N^4-
 \sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p
 \right)\right]\\
&\times\sinh\!\left(
\beta_N\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p
\right)\widehat\tau_i(U,m).
\end{aligned}}
\tag{5}
\]

The full Wilson weight changes under (2). Equation (5) keeps that
change exactly. In contrast, the unweighted Haar integral of each
complete source in (4) is zero. This unweighted cancellation supplies
neither the value nor the sign of (5).

At any fixed mass, a real linear combination of the two original
source polynomials also satisfies (4). If it is not identically zero,
it takes both signs on the original gauge domain. Since the full
Wilson weight is strictly positive, its original weighted integrand
also takes both signs. If it is identically zero, its physical integral
cannot be a strictly positive separator. The same conclusion holds
for the inherited pointwise positive character weight.

Thus **no real combination with coefficients independent of the gauge
integration variable is a pointwise nonnegative, nonzero original-source
separator**. This applies also to coefficients formed from already
integrated original readouts and evaluated on the possible \(P=0\)
set. It is a limitation of a pointwise sign argument. A positive
integrated separator may still follow from the signed correlation in
(5); that stronger correlation is not estimated here.

## 3. A smaller complete source-weighted error Gram

Retain the original full weights \(w(U)\) and \(w_J(U)\), and
the actual finite character centers from the parent packet. By (4),
the complete electric error vector is exactly

\[
\begin{pmatrix}
\widehat\tau_1-\widehat\tau_1^{\mathrm{char},J}\\
\widehat\tau_2-\widehat\tau_2^{\mathrm{char},J}
\end{pmatrix}
=\frac12\int dU\,
\left[w-w_J-\left.w\right|_{(2)}+\left.w_J\right|_{(2)}\right]
\begin{pmatrix}\widehat\tau_1(U,m)\\\widehat\tau_2(U,m)\end{pmatrix}.
\tag{6}
\]

Normalized product Haar has total mass one. Applying Cauchy--Schwarz
to every real combination of (6) bounds its outer product by

\[
\boxed{
\frac14\left[
\int dU\,
\left(w-w_J-\left.w\right|_{(2)}+\left.w_J\right|_{(2)}\right)^2
\widehat\tau_i(U,m)\widehat\tau_j(U,m)
\right]_{i,j=1,2}.}
\tag{7}
\]

This matrix is positive semidefinite. Its difference from the parent
matrix is exact and has a positive sign:

\[
\begin{aligned}
&\left[\int dU\,(w-w_J)^2
\widehat\tau_i\widehat\tau_j\right]_{i,j=1,2}
-\frac14\left[\int dU\,
\left(w-w_J-\left.w\right|_{(2)}+\left.w_J\right|_{(2)}\right)^2
\widehat\tau_i\widehat\tau_j\right]_{i,j=1,2}\\
&\qquad=
\boxed{\frac14\left[\int dU\,
\left(w-w_J+\left.w\right|_{(2)}-\left.w_J\right|_{(2)}\right)^2
\widehat\tau_i\widehat\tau_j\right]_{i,j=1,2}\succeq0.}
\end{aligned}
\tag{8}
\]

Every source in (8) has the same arguments \((U,m)\) as in (7).
To prove (8), first average the parent integrand with its transformed
value. The source product is even. The elementary identity expressing
twice a sum of two squares as the sum of the squared sum and squared
difference, applied to the two evaluated weight errors, gives the
displayed complete squares. The mixed
matrix entry is retained; it is not assigned zero.

The complete three-term weight expansion of (7), after this exact
change of variables, is

\[
\boxed{\begin{aligned}
\frac12\Bigg[\int dU\,\Big(&
\underbrace{w^2-2ww_J+w_J^2}_{\text{original three full weights}}\\
&-\underbrace{\left[
w\left.w\right|_{(2)}
-2w\left.w_J\right|_{(2)}
+w_J\left.w_J\right|_{(2)}
\right]}_{\text{three full weights at the center-related links}}
\Big)\widehat\tau_i\widehat\tau_j\Bigg]_{i,j=1,2}.
\end{aligned}}
\tag{9}
\]

The two mixed evaluations have equal complete integrals because
\(\widehat\tau_i\widehat\tau_j\) is even and (2) preserves Haar.
This accounts for the coefficient \(-2\) in each bracket. It does
not remove either signed mixed contraction. There are three complete
source products, \(\widehat\tau_1^2\),
\(\widehat\tau_1\widehat\tau_2\), and
\(\widehat\tau_2^2\), for each of the six displayed weights:
eighteen scalar families if evaluated in this form. The first nine are
the inherited families. A smaller positive-semidefinite bound is not
asserted to be cheaper to contract.

One of the additional full weights simplifies exactly:

\[
\boxed{
w\left.w\right|_{(2)}
=\exp\!\left[-2\beta_N\left(6N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p
\right)\right].}
\tag{10}
\]

The \(12N^3\) temporal plaquette variables cancel from this weight
only. They remain in the full source and in every other displayed
weight. In particular (10) does not cancel the signed physical center
(5).

The transformation in (2) is an auxiliary pairing inside each error
integral. It does not identify either pair of independent physical
histories in \(P\) or \(\widehat\delta\). Dividing (6)--(8) by
the actual positive \(Z_Nc_2\) and its square, respectively, preserves
their exact statements. The original two-history determinant/error-Gram
divisor remains \((Z_Nc_2)^4\); no character current replaces it.

## 4. Both character boundaries and every source contact remain

The original mass insertion is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\). It is unchanged
by (2). For every nonnegative integer \(r\), the exact complete
coefficient identity is

\[
\partial_m^r\widehat\tau_i(U,m)
=(-1)^r\widehat{\tau_i\Sigma^r}(U,m),\qquad
\left.\partial_m^r\widehat\tau_i(U,m)\right|_{(2)}
=-\partial_m^r\widehat\tau_i(U,m).
\tag{11}
\]

All Pfaffian derivatives and all source-row placements are included.
Every original left or right Haar derivative commutes with (2), because
the sign is central. Thus the entire differentiated source, including
its coefficient derivatives, obeys the same parity. Differentiating
(6)--(9) retains the product-rule derivative of every displayed weight
and every complete source; it does not mean differentiating a scalar
envelope.

For completeness, the finite-character force residual on one original
plaquette is

\[
-e^{-\beta_N}(X_{e,a}x_p)
\left[
I_{J+1}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{(J+1)/2}(U_p)
+I_{J+2}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{J/2}(U_p)
\right]\prod_{p'\ne p}k_J(x_{p'}).
\tag{12}
\]

This is the exact boundary already proved in
[the complete marked-current comparison](inputs/complete_marked_current_comparison.md),
not an asymptotic expression. For a plaquette reversed by (2), its
contribution to one half of (12) minus its transformed value is exactly

\[
\begin{aligned}
-\frac{e^{-\beta_N}}2(X_{e,a}x_p)\Bigg[&
I_{J+1}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{(J+1)/2}(U_p)
\left(\prod_{p'\ne p}k_J(x_{p'})
-(-1)^{J+1}\left.\prod_{p'\ne p}k_J(x_{p'})\right|_{(2)}\right)\\
&+I_{J+2}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{J/2}(U_p)
\left(\prod_{p'\ne p}k_J(x_{p'})
-(-1)^J\left.\prod_{p'\ne p}k_J(x_{p'})\right|_{(2)}\right)
\Bigg].
\end{aligned}
\tag{13}
\]

Indeed \(x_p\) and \(X_{e,a}x_p\) reverse sign, while the derivative
of the character with highest weight \(n\) acquires
\((-1)^{n+1}\). The two resulting boundary parities are opposite.
The remaining plaquette product also changes, so neither complete
boundary term can be deleted on that account. For an unchanged
plaquette both displayed parity factors are one; the rest of its full
product is still transformed. Summing all incident plaquettes and all
original endpoint velocities gives the complete force term.

The same substitution must be applied to the full source contacts
\(Q_\xi O\) and to every term of the original cubic Ward defect.
No parity for that entire defect is assumed. In particular its
fermionic variation contains the actual transformed full clover,
not only the adjoint hopping matrix. The original finite Ward identity
is evaluated before and after (2), with all transformed coefficients.
Neither (4) nor (10) justifies assigning the character readouts an
uncorrected Ward identity. The mass and actual-current normalization
contacts stay exactly those of the parent packet.

## 5. The reduction is strict in the first original response

### 5.1 The complete first response polynomial is nonzero

At fixed admitted \(N,m,\beta_N\), suppose the original complete
\(\widehat\tau_1(U,m)\) were identically zero as a gauge function.
Make a second change: negate every spatial link on slice zero only.
Every magnetic probe clover is unchanged, every electric probe clover
reverses sign, the sink and the full adjoint Wilson matrix are unchanged.
Both evaluations of the supposed zero polynomial vanish. Their exact
difference therefore says that the complete electric--electric
centered-response polynomial vanishes identically.

Integration of that consequence against the unchanged full Wilson
weight would give

\[
Z_N\,\partial_0^c\langle\chi^E,\chi^E\rangle_t=0.
\tag{14}
\]

This contradicts the imported actual-model theorem
[equations (20)--(21)](inputs/original_electric_magnetic_derivative_gram.md):
\(Z_N>0\) and
\(-\partial_0^c\langle\chi^E,\chi^E\rangle_t>0\).
Its complete physical trace retains both arc powers, all four spinor
outputs and both electric half-clovers. It is used only to disprove
the identically zero polynomial; the physical target probe remains
the full \(\chi\). Thus

\[
\boxed{\widehat\tau_1(U,m)\text{ is not identically zero in }U
\text{ at every parameter in (1).}}
\tag{15}
\]

Equation (15) is not a statement that its signed physical integral is
nonzero. That distinction is essential here.

### 5.2 The removed even remainder is also nonzero

The inherited exact tail bounds give

\[
N^{-276}<q_{N,J}<N^{-128},\qquad
k_J(1)=1-q_{N,J},\qquad
0<k_J(-1)\le N^{-8}+q_{N,J}<2N^{-8}.
\tag{16}
\]

The lower bound is [equation (14) of the original current-margin
obstruction](inputs/old_current_margin_obstruction.md); the upper
bound and pointwise positivity are retained from
[the complete character remainder](inputs/finite_character_positive_weight.md).
These concern the same prescribed cutoff, with no cutoff escalation.

At the identity configuration, the even part of the complete character
error in (8) is exactly

\[
\begin{aligned}
\frac12\Big[&1-(1-q_{N,J})^{6N^4}+N^{-96N^3}\\
&-k_J(-1)^{12N^3}(1-q_{N,J})^{6N^4-12N^3}\Big]
>\frac12\left(q_{N,J}-N^{-84N^3}\right)>0.
\end{aligned}
\tag{17}
\]

Here \(1-(1-q)^{6N^4}\ge q\),
\((2N^{-8})^{12N^3}\le N^{-84N^3}\), and
\(84N^3\ge84\cdot36^3=3919104>276\). The retained positive term
\(N^{-96N^3}\) makes the first displayed estimate strict. Every
spatially central flipped configuration remains an original compact
gauge configuration.

Both the error and the complete source are real analytic on the
connected full gauge manifold. By (17), the even error is nonzero on
an open neighborhood of the identity. By (15) and real analyticity,
the source cannot vanish throughout that open neighborhood, although
it does vanish at the identity itself. Their squared product is
strictly positive on a nonempty open set. Haar measure has full support.
Consequently the removed matrix in (8) has the strict entry

\[
\boxed{
\frac14\int dU\,
\left(w-w_J+\left.w\right|_{(2)}-\left.w_J\right|_{(2)}\right)^2
\widehat\tau_1(U,m)^2>0.}
\tag{18}
\]

This proves a strict improvement of the original source-weighted error
budget for every parameter in (1). No quantitative lower size for (18),
strict positive definiteness of the entire removed matrix, or positive
physical electric center is inferred.

## 6. Verification and the remaining original task

The accompanying exact verifier checks two method groups: the complete
original clover/plaquette geometry, both odd and even periods and adjoint
center invariance; and the full two-readout square identities, every
\(1,-2,1\) mixed-weight coefficient and both finite-character boundary
parities. The arbitrary-period proof and the strict analytic inference
are stated above; finite period checks do not substitute for them.
Source bytes are checked against the immutable PR #231 tree. These
provenance checks and reviewer replays add no method group.

There is no evaluated interacting electric center, no eighteen-family
contraction at the physical mass window, and no successful origin test.
The inherited strict Wronskian still transfers an eventual exclusion
of the electric origin on \(P=0\) to determinant nonvanishing. Equations
(7)--(18) improve the exact actual-source budget available to that test;
equations (4)--(5) identify why pointwise positivity cannot supply the
missing signed center. The original mass criterion, both independent
physical histories, actual \(c_2\), Ward line and ledger remain
unchanged. The reviewed score remains \(1011/25=40.44\).
