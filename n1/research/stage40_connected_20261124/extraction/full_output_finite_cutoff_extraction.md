# A complete finite-cutoff extraction from the physical output

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This fixes an extraction prescription on the **complete normalized
output logarithm**. It does not assume that its individual chart atoms
are invariant under a change of the coarse gauge field with the chart
base held fixed. The extracted lattice operators are gauge invariant;
their coefficients are determined by exact linear tests of the full
output, and the entire remainder is retained.

The input is a proved complete coefficient norm `epsilon` at coarse
radius `rho>0`, support exponent `4a>0`, retained Majorana radius two,
and strictly positive radii for every original source. It must include
the full scalar reference, Gaussian determinant, fine Pfaffian and
retained reference quadratic. The relevant complete budgets are
[complete_reference_budget.md](complete_reference_budget.md), (19) or
(23), according to the exact Gaussian split actually used.

The construction below is a finite-cutoff matching prescription. It
proves a bounded exact remainder, not an improvement of its engineering
dimension or a next-step contraction.

## 1. All sixty-eight local representatives

Use the full charge matrix and four Euclidean Clifford matrices of the
pinned Wilson model. The six mass matrices are

\[
 I,\quad \gamma_0\gamma_1\gamma_2,\quad
 \gamma_0\gamma_1\gamma_3,\quad
 \gamma_0\gamma_2\gamma_3,\quad
 \gamma_1\gamma_2\gamma_3,\quad
 \gamma_0\gamma_1\gamma_2\gamma_3.                            \tag{1}
\]

The ten first-derivative matrices are

\[
 \gamma_0,\gamma_1,\gamma_2,\gamma_3,
 \gamma_0\gamma_1,\gamma_0\gamma_2,\gamma_0\gamma_3,
 \gamma_1\gamma_2,\gamma_1\gamma_3,\gamma_2\gamma_3.          \tag{2}
\]

Every spinor index and all three adjoint colors remain in the
operators `sum_x chi(x)^T C Gamma chi(x)/2` and
`sum_x chi(x)^T C Gamma nabla_mu^U chi(x)/2`, respectively.
There are four derivative directions for each matrix in (2).
The derivative is the actual symmetric covariant nearest-neighbor
difference with its temporal spin sign, not a continuum replacement.

For the scalar gauge terms order the six planes as
`01,02,03,12,13,23`. For each unordered plane pair, including equal
planes, use the actual operator

\[
 \sum_x\operatorname{tr}_{\mathbf2}
       [F_p^{\rm clover}(x)F_q^{\rm clover}(x)],\qquad
 F_{\mu\nu}^{\rm clover}(x)
       =\frac18\sum_{\text{four positively oriented leaves at }x}
                             (U_{\rm leaf}-U_{\rm leaf}^{-1}).
                                                                  \tag{3}
\]

There are twenty-one operators in (3). In particular, all three
complementary-plane terms `01,23`, `02,13`, and `03,12` remain.
Together with the vacuum density this gives `1+6+40+21=68`.
The exact Clifford transpose identities in the earlier
[forest symmetry calculation](../../stage40_20261124/extraction/forest_symmetry_and_channels.md)
give (1)--(2); no microscopic coordinate-group reduction is imposed
on the asymmetric forest block.

These are the complete strictly gauge-invariant local tensor types
through engineering dimension four. Classification of an integrated
jet must additionally consider a possible degree-three Chern--Simons
density before using global gauge invariance. The separate summed-Ward
argument described in Section 7 is required for that question; a
finite left inverse alone is not its proof.

## 2. Vacuum and complete fermion tests

Write the source-free retained quadratic of the actual output at
identity coarse links as

\[
 \frac12\sum_{x,y}\chi(x)^T C M(x,y)\chi(y).                \tag{4}
\]

The canonical Grassmann coefficient determines the entire skew matrix
`C M`. Global color invariance gives its full adjoint identity tensor;
this statement does not select a color subspace. Translation covariance
includes the actual antiperiodic temporal seam.

For each endpoint displacement use all shortest torus lifts with equal
weights. If a lift differs by `n_mu L_mu` from the displayed displacement,
multiply its matrix entry by `(-1)^(n_0)` before assigning `exp(i p dot r)`.
At the allowed thermal momenta this recovers the original matrix exactly.
Reversal permutes the full lift family, including an antipodal tie.
This is the exact seam convention in the previously reviewed
[complete coefficient extraction](../../stage40_20261124/extraction/complete_coefficient_extraction.md).
Use it on the full summed matrix (4), rather than on presumed invariant
individual atoms, and denote the resulting trigonometric interpolant
by `M(p)`.

The vacuum coefficient is the scalar output at identity links divided
by the actual number of coarse sites. For each matrix in (1), the
mass coefficient is `Tr_(spin,color)(Gamma^dagger M(0))/12`.
For each matrix in (2) and direction `mu`, the kinetic coefficient is
`Tr_(spin,color)(Gamma^dagger partial_(p_mu) M(0))/(12i)`.
The trace includes every spinor and color coordinate; its normalization
is `4*3=12`.

On tori whose periods are at least nine, these tests are an exact
left inverse of all forty-six representatives. The symbol of their
central difference is `i sin(p_mu)`, with value zero and derivative
`i` at zero. A mass symbol is constant. The Clifford matrices are
orthogonal in the complete trace, with squared norm twelve.
The scalar and fermion tests do not mix because their Grassmann
degrees differ.

The complete canonical quadratic norm at radius two, conversion to
the skew matrix, and the shortest-lift bound
`|r|_1<=|Y|-1` give

\[
 |\text{each mass coefficient}|\le\epsilon/2,\qquad
 |\text{each kinetic coefficient}|\le\epsilon/(2a).         \tag{5}
\]

Indeed `|Y|^k exp(-a|Y|)<=k! a^(-k)` pays each displacement moment.
All winding contributions already present in the actual matrix enter
these finite-volume tests. None is discarded.

## 3. Exact tests separating all twenty-one gauge operators

The following tests act on the scalar part of the complete physical
output, with both fermion source lists set to zero only for the purpose
of reading that coefficient. They do not replace the full effective
action or its field space.

Let `T=-i sigma_3/2`. Each test assigns
`U_e(t)=exp(t k_e T)`, where every `k_e` is zero, one or minus one.
All nonzero links start in the fixed cube `{3,4,5}^4`, with at most
81 possible starting vertices. The complete list of the twenty-one
tests, including every oriented link and sign, is saved in
[finite_cutoff_gauge_probes_certificate.json](finite_cutoff_gauge_probes_certificate.json).
Use exactly these same finite link patterns on the **actual** torus.
When every period is at least nine their clover responses are independent
of the period, because the entire affected neighborhood fits without
identification. No output from a different volume is substituted.

For a plane at a site, let `L_p` be the sum of the four integer
plaquette fluxes in its clover, and `M_p` the sum of their cubes.
The actual matrix exponential gives

\[
 F_p^{\rm clover}(t)
       =\frac t4 T L_p+\frac{t^3}{24}T^3M_p+\text{the exact higher series}.
                                                                  \tag{6}
\]

Using `tr T^2=-1/2` and `tr T^4=1/8`, the two required ordinary
Taylor coefficients of (3) are exactly

\[
 [t^2]O_{pq}=-\frac1{32}\sum_xL_p(x)L_q(x),\qquad
 [t^4]O_{pq}=\frac1{768}\sum_x
                       [L_p(x)M_q(x)+M_p(x)L_q(x)].           \tag{7}
\]

The first twenty test rows use `[t^2]`; the last uses `[t^4]`.
The exact verification is
[verify_finite_cutoff_gauge_probes.py](verify_finite_cutoff_gauge_probes.py).
It finds quadratic rank twenty with the sole null vector
`(01,23)-(02,13)+(03,12)`. For the saved last test the fourth-order
response of precisely this vector is

\[
                         -78/768=-13/128.                    \tag{8}
\]

The determinant of the integer matrix before the row factors
`-1/32,...,-1/32,1/768` is

\[
                  -10742059174401492185948648034777600.       \tag{9}
\]

Every entry of the inverse response matrix is stored as an exact
rational in the certificate. Both left and right inverse residuals
are exactly zero. The sum of the absolute entries in its first twenty
columns is

\[
 \frac{3226386384468975005831980553682744}
      {6993528108334304808560317730975}<462,
\]

and the absolute sum in its last column is exactly `384/13<30`.
An independently different replay using complete oriented loop words
is recorded in
[the independent certificate](../quartic/finite_cutoff_clover_independent_certificate.json).

Apply these same twenty-one Taylor coefficient tests to the full scalar
logarithm, and multiply the resulting column by the saved inverse
matrix. This defines all twenty-one running gauge coefficients and is
an exact left inverse on (3), including its orientation-odd combination.
Higher interactions may contribute to this finite-cutoff prescription;
their complete residual remains in Section 4.

Every positive-degree test coefficient comes from an atom containing
one of the 81 changed-link anchors. The joint analytic norm therefore
gives `[t^n]` absolute bound `81 epsilon rho^(-n)`. Consequently

\[
 \boxed{
   \sum_{\text{all 21 gauge coefficients}}|\text{coefficient}|
       \le81\epsilon\left(\frac{462}{\rho^2}
                                      +\frac{30}{\rho^4}\right).}
                                                                  \tag{10}
\]

No individual chart atom was assumed gauge invariant in this argument.

## 4. Exact normal form, all matching conditions, and full remainder

Subtract from the physical output the vacuum term and all sixty-seven
representatives with the coefficients in Sections 2--3. Define the
remainder by this exact subtraction. On every torus with periods at
least nine the sixty-eight displayed tests of that remainder vanish.
The coefficient matrix is block diagonal between vacuum, fermion
degree two and scalar positive gauge degree; its three blocks are
the identity, the complete Clifford moment identities, and the exact
matrix (7)--(9).

Each subtracted operator is gauge invariant with its full spinor,
color and site contraction. Thus the complete remainder has the exact
gauge and source transformation law of the physical output. The original
forest transformation identity, with its quadratic insertion and source
shift, remains the one stated in the earlier extraction proof; there
is no claim that the asymmetric forest has the microscopic coordinate
group pointwise.

The complete rooted norms of one mass, kinetic and gauge representative
are, respectively, bounded by

\[
 24e^a,\qquad216e^{3\rho+2a},\qquad1250e^{12\rho+17a}.       \tag{11}
\]

These are the already checked full-entry and clover support counts of
[full_covariant_extraction.md](full_covariant_extraction.md), Section 5;
their validity does not require atomwise invariance of the input.
Equations (5), (10), (11) give the exact remainder estimate

\[
 \boxed{\begin{split}
 \|\text{remainder}\|_{a,2,\rho,\text{all marks}}
  \le\epsilon\bigg[
     2+72e^a+\frac{4320}{a}e^{3\rho+2a}
    +101250e^{12\rho+17a}
                   \left(\frac{462}{\rho^2}+\frac{30}{\rho^4}\right)
                    \bigg].
 \end{split}}                                                   \tag{12}
\]

All original-source terms and all retained degrees at least three are
unchanged by the subtraction. At any `0<h_chi<=2`, their complete
bounds therefore remain

\[
 \|\text{all retained degrees at least }n\|
              \le(h_\chi/2)^n\epsilon\quad(n\ge3),\qquad
 \|\text{source-free degrees at least four}\|
              \le(h_\chi/2)^4\epsilon.                       \tag{13}
\]

The original-source polynomial, every contact, every nonlinear coarse
link term, every winding, and every saturated coefficient remain.
Only the displayed coefficient coordinates have been separately named.

## 5. Exact dependent-basis prescription on the smaller tori

The nine-period rank calculation is not used on a smaller torus.
Here is a separate finite prescription with an explicit uniform bound.
It handles exact algebraic dependencies of the chosen lattice
representatives; it changes no physical variable.

Take the actual coordinate patch consisting of the first
`min(L_mu,9)` sites in every direction, with periodic identifications
retained. It has at most 6561 vertices and at most 26244 directed
links. Vary each of these links in its complete three-coordinate
Cayley chart

\[
 U_e(w)=\frac{(1-w_e\cdot w_e)I+2i\,w_e\cdot\sigma}
                         {1+w_e\cdot w_e}.                   \tag{14}
\]

For real `w` this is an actual SU(2) link. For the coefficient tests use
`r_C=min(rho,1)/24`. The Pauli exponential coordinate of (14) has
complete three-coordinate norm at most
`4(3r_C)/(1-(3r_C)^2)<=32 min(rho,1)/63<rho`, so the full output
has a valid coefficient norm on this positive test polydisc. Every
retained fermion coordinate in the patch is independently available
at radius two.

Form the exact response matrix of the sixty-seven nonconstant
representatives to all canonical test coefficients of retained degree
zero or two and Cayley total degree at most

\[
                     16\cdot26244=419904.                    \tag{15}
\]

Each coefficient is specified by the fixed lexicographic order of
sites, link directions, the three Cayley coordinates, full fermion
coordinates, and monomial powers. This is a finite exact matrix.
Choose the lexicographically first maximal set of independent columns,
then the first row set giving a nonzero square determinant. Apply
those same coefficient tests to the full physical output and solve
this square system by its adjugate divided by its determinant.
Set only the **dependent coefficient labels** to zero. The full physical
fields and the remaining output are unchanged. The vacuum coefficient
is still its actual scalar value per site.

The degree cutoff in (15) is sufficient, rather than a proposed
numerical stopping rule. Every clover-pair monomial contains at most
eight link matrices, and every adjoint nearest-neighbor term contains
at most two. Multiplication by
`product_(patch links)(1+w_e dot w_e)^8` converts any linear
combination into a polynomial of total degree at most 16 times the
number of patch links. Its constant denominator equals one. Thus
vanishing of all the tests in (15) is exactly vanishing of the full
restriction. Any nonzero Taylor monomial of a translation-invariant
representative is supported in a three-site coordinate box; a
translation puts it inside this patch, including the entire periodic
direction when that direction is short. Therefore these tests detect
every exact dependence of the actual full-volume representatives.

This construction returns the exact operator whenever its input is in
their actual independent span. Only the genuinely independent matching
conditions can be imposed on a torus where the written representatives
are dependent. No rank assertion from a larger torus is imported.

For a fully explicit bound, all entries of this finite response matrix
belong to `2^(-16) Z[i]`: the pinned charge/Clifford entries are unit
Gaussian integers, and the only counterterm denominators are the
displayed powers of two in the Majorana, difference and clover
normalizations. More explicitly, a clover pair has prefactor `1/64`;
a Majorana mass has `1/2`; a kinetic term has `1/2` from its Majorana
form, `1/2` from the symmetric difference and at most `1/2` from
the complete adjoint trace formula. Their fundamental Cayley
numerators have Gaussian integer coefficients. The common denominator
and its inverse Taylor series have integer coefficients as well.
Canonical Grassmann reordering changes only integer signs and sums.
Thus `2^16` is a conservative common denominator at every degree;
there is no factorial denominator from a Taylor derivative convention.
At Cayley radius `1/24`, at most `11^4` operator anchors
can meet the varied patch, and a bound for every matrix entry is

\[
                         B_0=2^{20}11^4\,24^{419904}.          \tag{16}
\]

A nonzero minor of order `r<=67` consequently has absolute determinant
at least `2^(-16r)`; its cofactors cost at most `(r-1)!B_0^(r-1)`.
Every tested coefficient of the full output is at most
`6561 epsilon r_C^(-419904)`. The following deliberately larger
constant bounds the sum of all nonconstant extracted coefficients:

\[
 \boxed{\begin{split}
 C_{\rm small}(\rho)
    ={}&6561\cdot68^2\cdot67!\cdot2^{1088}
               (2^{20}11^4\,24^{419904})^{67}
               \left(\frac{24}{\min(\rho,1)}\right)^{419904},\\
 \sum_{\text{nonconstant labels}}|\text{coefficient}|
    &\le C_{\rm small}(\rho)\epsilon.
 \end{split}}                                                   \tag{17}
\]

It is finite, positive and independent of the actual volume. With the
largest representative bound in (11), the exact small-torus remainder
is at most

\[
 \epsilon\left[2+C_{\rm small}(\rho)
   \max\{24e^a,216e^{3\rho+2a},1250e^{12\rho+17a}\}\right].   \tag{18}
\]

The higher-degree and original-source statements (13) are unchanged.

## 6. Application and the reference budget

When the complete compact coarse-analytic theorem supplies the input
norm, use its **full** constant from the actual reference split in
every formula above. For the local-staircase Gaussian branch this is
`epsilon_full,E(g)` in (23) of the reference-budget proof. The scalar
classical value, its `g^(-2)` factor, exact normalized gauge kernel,
Gaussian determinant, fine Pfaffian, retained Gaussian, original Haar
and guarded Jacobian all keep their prescribed places in that identity.

This is an actual finite-volume extraction, with an explicit independent
or dependent-basis prescription on every compatible torus. It proves
all displayed coefficient and exact-remainder bounds after gauge
integration, including every higher fermion degree. It does not tune
the mass, prove a continuum limit, establish an irrelevance gain, or
verify that an actual later output satisfies the next input hypotheses.

## 7. Classification and the Chern--Simons caveat

The exact left-inverse theorem above is separate from a classification
of the continuum engineering jet. In particular, gauge invariance of
the **summed** scalar functional permits an infinitesimally invariant
Chern--Simons three-form multiplied by a constant one-form before
large gauge transformations are considered. The four such possible
degree-three channels must be examined, not silently omitted.

Their direct low-degree Ward calculation and exclusion for the genuine
cover bulk coefficients are given separately in
[summed_scalar_ward_and_chern_simons.md](summed_scalar_ward_and_chern_simons.md).
That argument requires the actual cover-consistency statement for the
convergent coefficient expansion. A mere uniform norm at unrelated
finite volumes would not suffice. Finite-volume artifacts remain in
the exact remainder (12) or (18); no exact zero is inferred for every
finite-volume Chern--Simons-like Taylor moment.
