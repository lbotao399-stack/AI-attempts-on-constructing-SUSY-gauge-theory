# Matched BV/Ward coefficient: actual contraction reuse and unchanged conditioning

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/bv_cost_acceptance_36`. This is an internal AI calculation.
Scientific input: PR 219, commit
`cf04f3e55e27f4948e592b68417876e33a29ad59`, tree
`9a43dba02d745ee335ab9bdf45a4da23f3d2e754`.

The comparison concerns the first commuting supersymmetry-ghost/source
coefficient in the companion finite BV pilot. It does not assume a
completed higher-ghost quantum master action. The same original Wilson
matrix, oriented Majorana measure, bare mass, full clovers, four-spinor
probe, both readouts and antiperiodic time condition occur on both sides.
No scoring field is changed.

## 1. The complete physical coefficients that must be computed

The original fields and test rows have the definitions in
`inputs/current_and_ward.md`. In particular, the supersymmetry spinor
`xi` is commuting and antiperiodic in time. The independent probe source
`eta` is odd and is placed on the left of the odd probe. Thus
`eta^T chi(0)` is even. A second odd source, when used to generate an
original odd current, is also placed on the left. These are the even
source-exponent conventions of the companion BV calculation; none of
these external generators is an extra physical gluino mode.

With the original point probe, the two readouts are exactly

\[
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),
\qquad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
\tag{1}
\]

The trace in (1) retains all four output spinor positions. The complete
physical sources are `chi(t)`, `partial_0^c S_0(t)` and
`partial_0^c T_0(t)`, with the original spatial sums and
`t=N/3`. Their six scalar values are `c_i,s_i,tau_i`.
The unnormalized values, denoted by the inherited hats, satisfy

\[
\widehat c_i=Z_Nc_i,\quad
\widehat s_i=Z_Ns_i,\quad
\widehat\tau_i=Z_N\tau_i,
\quad
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\quad
\widehat\delta=
\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1.
\tag{2}
\]

The products in (2) are products of complete gauge integrals. Their
integral representation contains two independent gauge histories.
Squaring the residual retains four. Replacing either product by a
same-history expectation changes the physical problem.

At an invertible gauge field, a common computation can factor the full
`CD_W` once, compute its oriented Pfaffian, and solve against the four
columns of the identical full probe. It then applies the full sink rows.
This is the same computation for the direct Ward and BV coefficient.

| Quantity after common reuse | Exact bounded workload on one gauge field |
|---|---:|
| Complete vacuum Pfaffian | One |
| Right-hand sides for the unchanged full probe | Four |
| Sink rows before combining centered differences | Twenty |
| Sink rows after combining the centered differences exactly | Twelve |
| Entries of the resulting complete sink/probe covariance block | Forty-eight |
| Entries needed by all six traces in the pinned charge/spin frame | Twelve |
| Original scalar readouts | Six |

The twelve sink rows are the four rows of each of `chi(t)`,
`[S_0(t+1)-S_0(t-1)]/2` and `[T_0(t+1)-T_0(t-1)]/2`.
In the pinned frame, `C` and `C gamma_0` have the same four nonzero
positions; both traces use all four of them. This explains the last
reduction without deleting a spinor output. This is an explicit
evaluation workload, not a claim of minimal arithmetic complexity or
an assertion that a factorization of the physical large matrix has
been performed.

For the actual first allowed period, the matrix has

\[
12\,36^4=20155392
\tag{3}
\]

Majorana positions. The 36-position method fixture in section 4 is a
different, explicitly stated finite geometry.

## 2. What is shared before and after the integrations by parts

Before performing the full Haar and Berezin integrations by parts,
the variation of the Wilson action has both a one-gluino part and the
complete point-split three-gluino part. Multiplication by the original
one-gluino probe gives two- and four-gluino coefficients. The variation
of the probe has a zero-gluino contribution from `Q_xi lambda` and a
two-gluino contribution from differentiating every gauge-dependent
clover coefficient. The latter must not be discarded at overlapping
support or inside a block.

The companion BV calculation produces precisely these same ordered
polynomials. It does not introduce a second physical Pfaffian family.
The complete generating ranks are therefore as follows.

| Exact requested object | Fermion degrees before any valid integrated reuse |
|---|---|
| Vacuum normalization | 0 |
| Original linear-current/probe pair | 2 |
| First ghost/probe Ward coefficient, including its insertion contact | 0, 2, 4 |
| Its complete mass derivative | 2, 4, 6 |
| Two complete `B_0` insertions in a source-weighted defect test | 2, 4, 6 |
| That two-defect test with a mass insertion | 4, 6, 8 |

These degrees label sectors, not numbers of algebraically independent
scalars. Every coefficient in a sector retains its complete signed
contraction. A gauge or coupling derivative of a coefficient also
retains the derivative of every source row. In particular,
`g^2/4=1/beta` in the complete cubic `B_0`, so differentiating that
coefficient gives `-1/beta^2` times the same cubic polynomial.

After the exact full integrations by parts at the original separated
cut, the inherited identity is

\[
\widehat s_i+\widehat b_i+m\widehat c_i=0.
\tag{4}
\]

It permits the same two-source reuse on either route. Using (4) to
obtain `b_i` is algebraic reuse of the proved identity; it is not an
independent numerical evaluation of the original cubic insertion.
It would be incorrect to charge the direct Ward route for every
unreused four-gluino term while giving only the reduced two-source
cost to the BV route.

For a fixed set of the already defined test rows `h`, the exact
bordered-Pfaffian identity is

\[
\frac{1}{\operatorname{Pf}C}
\operatorname{Pf}
\begin{pmatrix}
 CD_W & (h_1,\ldots,h_{2r})\\
 -(h_1,\ldots,h_{2r})^T & 0
\end{pmatrix}
=
\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}C}
\operatorname{Pf}
\bigl[h_j^T(CD_W)^{-1}h_k\bigr].
\tag{5}
\]

Here the columns `h_j` are transposes of the original source rows,
and `2r` is their even number. The ordered source convention fixes
the same sign on both sides. Equation (5) is first verified where
the full matrix is invertible; its left side is the polynomial
continuation on every kernel stratum. A zero of the vacuum Pfaffian
does not require the source coefficient to vanish. Dropping the
stratum or separately dividing its terms by the vacuum Pfaffian
would be invalid for both methods.

The complete mass response uses the inherited insertion
`Sigma=lambda^T C lambda/2`, summed over every site. On the invertible
chart the identities are

\[
\partial_m\operatorname{Pf}(CD_W)
=\frac12\operatorname{Pf}(CD_W)
                  \operatorname{Tr}D_W^{-1},
\qquad
\partial_m D_W^{-1}=-D_W^{-2}.
\tag{6}
\]

The capital trace in (6) runs over the whole lattice, all colors and
all spinor positions. After the gauge integral and normalization,
for any mass-independent original source product,

\[
\partial_m\langle O\rangle
=-\langle O\Sigma\rangle
 +\langle O\rangle\langle\Sigma\rangle.
\tag{7}
\]

Thus neither the Pfaffian score nor the normalization contact is
saved by rewriting the Ward coefficient as a BV defect. Equation
(7), its source-polynomial continuation, and the complete coupling
response are identical. In differentiating (4), the explicit
`m chi` term supplies `c_i`; the sum of normalization contacts
cancels only after the entire exact Ward sum has been assembled.
Individual readout responses still contain their contacts.

## 3. Error must be certified against the same current and determinant

In this section a tilde on an existing hatted readout means a
certified center for that same unnormalized integral. The corresponding
`epsilon` with the same subscript is its nonnegative absolute error.
For example,
`|widehat c_1-tilde widehat c_1|<=epsilon_(widehat c_1)`.
No new source or normalization is introduced.

Form the centers of `P` and `widehat delta` from (2). The following
error bounds keep all product errors:

\[
\begin{aligned}
\varepsilon_{\widehat\delta}={}&
|\widetilde{\widehat c}_1|\varepsilon_{\widehat\tau_2}
+|\widetilde{\widehat\tau}_2|\varepsilon_{\widehat c_1}
+\varepsilon_{\widehat c_1}\varepsilon_{\widehat\tau_2}\\
&+|\widetilde{\widehat c}_2|\varepsilon_{\widehat\tau_1}
+|\widetilde{\widehat\tau}_1|\varepsilon_{\widehat c_2}
+\varepsilon_{\widehat c_2}\varepsilon_{\widehat\tau_1},\\[1mm]
\varepsilon_P={}&
|\widetilde{\widehat s}_2|\varepsilon_{\widehat\tau_1}
+|\widetilde{\widehat\tau}_1|\varepsilon_{\widehat s_2}
+\varepsilon_{\widehat s_2}\varepsilon_{\widehat\tau_1}\\
&+|\widetilde{\widehat s}_1|\varepsilon_{\widehat\tau_2}
+|\widetilde{\widehat\tau}_2|\varepsilon_{\widehat s_1}
+\varepsilon_{\widehat s_1}\varepsilon_{\widehat\tau_2}.
\end{aligned}
\tag{8}
\]

If `|tilde widehat delta|>epsilon_(widehat delta)`, both methods
therefore have the same quotient enclosure,

\[
\left|\mathfrak m-
\frac{\widetilde P}{\widetilde{\widehat\delta}}\right|
\le
\frac{
\varepsilon_P|\widetilde{\widehat\delta}|
+|\widetilde P|\varepsilon_{\widehat\delta}}
{(|\widetilde{\widehat\delta}|-\varepsilon_{\widehat\delta})
 |\widetilde{\widehat\delta}|}.
\tag{9}
\]

For the complete physical current, the common scale is the original
`c_2`; the same partition factors cancel exactly in

\[
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
=\frac{P}{\widehat c_2^{\,2}},
\qquad
\frac{\delta}{c_2^2}
=\frac{\widehat\delta}{\widehat c_2^{\,2}}.
\tag{10}
\]

For example, when
`|tilde widehat c_2|>epsilon_(widehat c_2)`,

\[
\begin{aligned}
\left|\frac{P}{\widehat c_2^{\,2}}
      -\frac{\widetilde P}{\widetilde{\widehat c}_2^{\,2}}\right|
\le{}&
\frac{\varepsilon_P}
 {(|\widetilde{\widehat c}_2|-\varepsilon_{\widehat c_2})^2}\\
&+\frac{|\widetilde P|\varepsilon_{\widehat c_2}
 (2|\widetilde{\widehat c}_2|+\varepsilon_{\widehat c_2})}
 {(|\widetilde{\widehat c}_2|-\varepsilon_{\widehat c_2})^2
  |\widetilde{\widehat c}_2|^2}.
\end{aligned}
\tag{11}
\]

Replacing `P` everywhere in (11) by `widehat delta` gives its exact
determinant counterpart. Correlated enclosures may improve (8), but
the BV label does not alter the centers, the current denominator or
the conditioning factors in (9)--(11).

For comparison, separately normalizing one source estimate incurs
the complete partition contact. If the center `tilde Z_N` has error
`epsilon_(Z_N)` and `|tilde Z_N|>epsilon_(Z_N)`, then

\[
\left|\frac{\widehat c_i}{Z_N}
-\frac{\widetilde{\widehat c}_i}{\widetilde Z_N}\right|
\le
\frac{\varepsilon_{\widehat c_i}}{|\widetilde Z_N|-\varepsilon_{Z_N}}
+\frac{|\widetilde{\widehat c}_i|\varepsilon_{Z_N}}
 {|\widetilde Z_N|(|\widetilde Z_N|-\varepsilon_{Z_N})}.
\tag{12}
\]

Computing the common ratios (9)--(10) before introducing separate
partition intervals avoids this additional interval inflation. That
reuse is equally available on the direct and BV routes. It is not
a deletion of the physical Pfaffian or connected response.

## 4. An actual complete Wilson contraction fixture

`wilson_fixture.py` constructs the entire `3 x 1 x 1 x 1`
Wilson-Majorana matrix, with all 36 fermionic positions and

\[
m=\frac1{2592}.
\tag{13}
\]

Every spatial link is an actual SU(2) quarter-turn element. Its axis
is cycled with the time slice. The time links are identity except
for a nontrivial quarter-turn holonomy at the last link; that last
fermion hop also has the antiperiodic minus sign. All adjoint
matrices are checked against the fundamental SU(2) matrices.
The original Clifford/charge frame is checked exactly.

The code constructs every original four-leaf clover at all three
sites. It constructs all four output rows of `chi`, `S_0` and
`T_0` from these clovers, and verifies the full row identity

\[
S_0=\gamma_0\chi-2T_0.
\tag{14}
\]

The eight source rows tested are all four components of `chi(1)`
and all four components of `chi(0)`. Their combined row rank is
exactly eight. All 36 gluino variables remain integrated.

For every even subset of these eight sources, the verifier performs
two independent exact evaluations: the bordered full-matrix
Pfaffian on the left of (5), and a recursive source Pfaffian using
one common covariance table on the right. The full vacuum
Pfaffian is also squared and checked against an independently
computed full determinant. The measured coefficient counts are

\[
\begin{array}{c|rrrrr}
\text{source degree}&0&2&4&6&8\\\hline
\text{distinct subsets}&1&28&70&28&1\\
\text{nonzero coefficients}&1&28&70&28&1
\end{array}
\tag{15}
\]

Thus all 128 tested coefficients are nonzero. They use one vacuum
Pfaffian and the same 28 unordered covariance entries. An
unreused Wick expansion of the 127 nonempty subsets has

\[
28+70\cdot3+28\cdot15+105=763
\tag{16}
\]

monomials. Equation (16) is not the number of independent physical
calculations: every higher coefficient is built from the same
pair table. The direct Ward and BV representations share this
table. No runtime advantage is inferred from symbolic lengths.

The measured 128/28 counts apply to exactly these eight complete
`chi` rows. The actual point-split cubic `B_0` also contains other
physical rows and link derivatives of `D_W`; they need not lie in
this eight-row span. Accordingly (15)--(16) are not a measured
total cost for evaluating the full cubic Ward/BV defect.

The separate `blocking/verify_actual_wilson_cubic_response.py` check
evaluates the actual local-ghost cubic link response on this same
36-coordinate Wilson fixture. All five incident links and all three
adjoint generators are retained. Its fifteen derivatives each keep
the full four-by-four ghost/probe matrix and every original probe
clover contact. The sixty variation rows span twelve dimensions;
adding the original four probe rows gives rank sixteen. The sixty
differentiated probe rows have rank twelve, and the combined
variation/original-probe/differentiated-probe rows have rank
twenty-four. These source ranks do not remove the full covariance
needed by the density response.

The fifteen actual Wilson derivatives have 132 nonzero upper-matrix
pair occurrences, using 62 distinct pairs. Their complete four-field
Wick assembly generates `132*16*3=6336` summands before simplification.
They are compared with fifteen reused matrix contractions using one
complete covariance matrix and one complete vacuum Pfaffian. Fifteen
independent full vacuum-Pfaffian derivatives and fifteen independent
bordered-Pfaffian derivatives provide further checks; the latter test
one ordered output pair per derivative, while the complete Wick/matrix
comparisons keep all sixteen output pairs. The cubic and probe-contact
matrices are both nonzero. These are actual contraction counts on the
declared fixture, not a count of independent Wick monomials and not
a measured cost for the original `N^4` gauge integral.

The same separate check differentiates all eighteen original positive
plaquettes for the complete gauge force, and evaluates the complete
linear gluino-shift term before using its disjoint fermion support.
Together with the retained cubic and probe contacts, it verifies the
full four-by-four first-ghost/probe BV coefficient against the negative
source-inclusive gauge divergence. Its explicit coupling is
`g^2=1/log(3)`, `beta=4 log(3)`. The fixed-field coefficient is nonzero;
it is not set to zero before Haar integration. This supplies an actual
full-coefficient method match on the short geometry, not an original
integrated Ward bracket or a trajectory-valid residual.

The complete mass derivative is checked independently for source
degrees `0,2,4,6`. One calculation differentiates the full bordered
Pfaffian by all eighteen nonzero upper-triangular pairs of the
36-position charge matrix. The other uses (6), the derivative of
the same full covariance, and the complete vacuum score. The
resulting insertion degrees are `2,4,6,8`. There is no deletion of
coincident mass insertions.

Finally the code uses the same actual probe and both original
spinor traces to evaluate all six *conditional* readouts at `t=1`,
including both sides of each centered difference. Their full exact
rational values are in `reused_pfaffian_verification.json`. Useful
strict bounds on this one conditional fixture are

\[
\frac14<c_2<\frac13,\qquad
\frac1{32}<c_1\tau_2-c_2\tau_1<\frac1{16},
\qquad
-9<\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}<-8.
\tag{17}
\]

Here every quantity in (17) is expressly conditional on the stated
single fixed gauge field. It is not a physical gauge-integrated
center. Choosing exact dyadic centers with error `2^(-256)` per
readout, the verifier checks (8)--(11) by rational arithmetic and
obtains errors strictly smaller than

\[
2^{-240}
\quad\text{for the conditional quotient},\qquad
2^{-245}
\quad\text{for each conditional quotient by }c_2^2.
\tag{18}
\]

This demonstrates the matched conditioning calculation on actual
Wilson/clover source data. It proves no favorable physical sign
or small residual; even the conditional quotient in (17) is far
from the requested residual.

The period-three sources overlap. Consequently their insertion
contacts must remain; this fixture does not assert the separated
Ward equation (4) at this geometry. It is not the original
`N^4` family, has no gauge quadrature, and supplies no estimate at
`beta_N=4 log N`. The analytic matched identities, not this small
fixture, keep the original large-period separated cut.

A separate exact eight-position skew-matrix example checks a kernel
stratum: its vacuum Pfaffian is zero while its retained two-source
bordered coefficient is `-30`. This is solely a polynomial-minor
method check. It is not called a Wilson field or an admissible mass.

## 5. The finite BV identity does not yet tune the mass

For the actual compact Haar/Berezin integration cycle, the matched
first ghost/probe coefficient of the BV-Stokes integral is zero
at every bare mass. Its vanishing is the direct Ward identity with
all breaking and contact terms retained. It therefore supplies no
new scalar root condition by itself.

Eliminating the same `s_i` in (2) using (4) gives exactly

\[
\boxed{
P=m\widehat\delta
  +\widehat b_1\widehat\tau_2
  -\widehat b_2\widehat\tau_1,
\qquad
\mathfrak m=m+
\frac{\widehat b_1\widehat\tau_2
     -\widehat b_2\widehat\tau_1}{\widehat\delta}.
}
\tag{19}
\]

Thus the unknown signed mixed response and determinant coexistence
remain exactly the original ones. The cancellation of an integrated
total derivative does not imply that the unintegrated QME defect
vanishes or that its source-weighted norm is small relative to the
same separated-current signal. An exact compatible blocking step
preserves this identity and its contacts; it supplies a useful
estimate only after its retained center and remainder have been
controlled in the normalization (10).

The admitted original trajectory still requires

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
\beta_N=4\log N,\quad |m_N|\le\frac1{2592},\quad
\delta_N(m_N)\ne0,\quad
N\mathfrak m_N(m_N)\longrightarrow0.
\tag{20}
\]

No original integrated center, sign bracket, determinant exclusion
at the same candidate mass, or strict combined residual family has
been obtained here. The conditional fixture (17) cannot be used
for any of them. Neither the already available coefficientwise
regularity bounds nor the first-ghost BV identity repairs this
missing signed input. Higher-ghost closure data, a full finite
quantum master action and a bounded approximation after blocking
are also not supplied by this coefficient comparison.

Five declared exact groups pass in the accompanying checker.
This is a finite method result and receives zero new completion
credit. The reviewed score remains `1011/25=40.44`; this note does
not change the scoring ledger or the acceptance criteria.

## Pinned original inputs

The complete copied input bytes and their Git/SHA-256 identities are
recorded in `source_registry.json`:

1. `current_and_ward.md`, Git blob
   `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
2. `complete_integrated_mass_response.md`, Git blob
   `8332761b54d4d15f704bfa08fb904b2a934a8242`.
3. `physical_current_discrete_wronskian.md`, Git blob
   `fea56c07aefea11f69174a4652f3d9c40f340e37`.

