# Quantitative supersymmetry constraints on all sixty-eight local coefficients

26 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
odd_calendar agent. Issue 146, Cliff40-12; Wilson–Majorana; frozen gate C15.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.

**Result.** The complete leading local Ward response controls all six mass
coefficients and all fifty-nine differences from the canonical gauge/kinetic
combination and the orientation-odd curvature combination. The squared-norm
constants are exactly bounded by `1/24` and `13/48`; the latter has
coefficientwise bound `3/32`. The vacuum, canonical normalization, and
orientation-odd coefficient remain explicit. Section 7 converts this to
the original gauge coefficient and complete local activity budgets.

This is a coefficient-conditioning theorem. Its application requires the
complete action-density Ward response, its comparison with the prescribed
variation, and the full remainder response. A small Ward expectation is
not that input. No physical Ward estimate, mass root, strict irrelevant
contraction, next-input admission, or C15 completion is proved here.

## 1. Exact inputs and the entire coefficient family

All input files, immutable Git blobs, SHA-256 hashes, and uses are in
[source_registry.json](source_registry.json). The proof uses:

- [The accepted complete finite-cutoff extraction, Sections 1–4 and 7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md).
- [The summed scalar classification and large-gauge calculation, Sections 2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/summed_scalar_ward_and_chern_simons.md),
  together with its actual [cover comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/cover_templates_and_bulk_jets.md).
- [The physical Wilson normalization and full odd variation, Sections 1 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).

The source retains the full four-spinor and all three adjoint colors.
The source-free local family has one vacuum coefficient, the six matrices

\[
I,\quad \gamma_0\gamma_1\gamma_2,\quad
\gamma_0\gamma_1\gamma_3,\quad
\gamma_0\gamma_2\gamma_3,\quad
\gamma_1\gamma_2\gamma_3,\quad
\gamma_0\gamma_1\gamma_2\gamma_3
\tag{1}
\]

in the mass operator `chi^T C Gamma chi/2`, the ten matrices

\[
\gamma_0,\gamma_1,\gamma_2,\gamma_3,\quad
\gamma_0\gamma_1,\gamma_0\gamma_2,\gamma_0\gamma_3,
\gamma_1\gamma_2,\gamma_1\gamma_3,\gamma_2\gamma_3
\tag{2}
\]

in each of the four operators `chi^T C Gamma nabla_rho^U chi/2`, and
all twenty-one unordered curvature pairs, including repeated planes,
from `01,02,03,12,13,23`. Thus the full list is `1+6+40+21=68`.
The exact integrated transpose identity is the source's

\[
(C\gamma_{\mu_1}\cdots\gamma_{\mu_k})^T
 =-(-1)^{k(k+1)/2}C\gamma_{\mu_1}\cdots\gamma_{\mu_k}.
\tag{3}
\]

No rotation symmetry of the asymmetric forest is imposed. The scalar
classification is a theorem for the **summed bulk engineering jet**.
Before the source's large-gauge argument there are four additional
integrated degree-three Chern–Simons possibilities. Their bulk coefficients
vanish by its exact pure-gauge comparison and cover limit. A uniform norm
on unrelated finite volumes would not prove this. Finite-volume artifacts,
all winding terms, and the full orientation-odd channel remain present.

The accepted finite-cutoff extraction is also retained exactly. Its twenty
quadratic gauge probes and one quartic probe are an exact left inverse of
the actual clover representatives, not an identification of finite-cutoff
coefficients with bulk engineering coefficients. Every statement below
about those extracted coefficients includes the response of its **entire
exact remainder**; see Section 6. The earlier atomwise-invariant extraction
is not used as an unconditional premise.

## 2. Original normalization and the full spinor Ward symbol

The color convention is `T_a=-i sigma_a/2` and
`tr_2(T_a T_b)=-delta_ab/2`. The bare continuum-leading gauge action is
`-g^(-2) sum_p tr_2 F_p^2`, and the canonical kinetic coefficient is one.
For the coefficient calculation only, record the original gauge
coefficients in a symmetric plane-by-plane array with entries

\[
\begin{array}{c|c}
\text{entry}&\text{normalized gauge coefficient}\hline
p=p&-g^2\,\text{coefficient of }\operatorname{tr}_{\mathbf2}F_p^2\\
p<q&-\dfrac{g^2}{2}\,
       \text{coefficient of }\operatorname{tr}_{\mathbf2}F_pF_q.
\end{array}
\tag{4}
\]

The lower triangle equals the upper triangle. Consequently the gauge
functional is exactly `1/(2g^2)` times the ordered plane-pair sum of
these entries times the full adjoint scalar product of the two curvatures.
The off-diagonal factor in (4) pays the two ordered occurrences. It changes
coefficient coordinates only. It changes no field, source, kernel, or
regulator. Inverting (4) costs `1/g^2` on the diagonal and `2/g^2` off it.

Use the source's odd variation with its commuting **full** spinor parameter.
Its lowest engineering terms, in a local patch, are

\[
 Q_\xi A_\mu=g\,\xi^TC\gamma_\mu\chi,
 \qquad
 Q_\xi\chi=-g^{-1}\sum_{\mu<\nu}
                    \gamma_\mu\gamma_\nu F_{\mu\nu}\xi.
\tag{5}
\]

The retained field in (5) has the complete canonical normalization of the
C13 representatives. This is the **prescribed** variation used to test
coefficients; an induced blocked variation must be compared to it with
all its insertions. On the thermal torus a globally constant nonzero
`xi` is forbidden. Equation (5) uses its constant jet in an interior
patch, or the corresponding local cover coefficient. Every derivative
of `xi`, actual seam term, and source contact remains in the full Ward
identity and in the comparison of Section 6. Zero momentum here is an
analytic coefficient coordinate, not an allowed zero thermal mode.

Multiply the Ward variation by `g`, factor its open `xi^T C`, and integrate
by parts in the local bulk jet. The complete coefficient of
`A_sigma(p) chi(-p)` from the dimension-four representatives is

\[
\begin{split}
 &\sum_{\mu<\nu}\sum_{\alpha<\beta}
 (\text{normalized gauge coefficient}_{\mu\nu,\alpha\beta})
 (p_\mu\delta_{\nu\sigma}-p_\nu\delta_{\mu\sigma})
 (\gamma_\beta p_\alpha-\gamma_\alpha p_\beta)\\
 &\quad+\sum_{\mu<\nu}\sum_{\rho=0}^3\sum_{\Gamma\text{ in }(2)}
 (\text{kinetic coefficient}_{\rho,\Gamma})
 (p_\mu\delta_{\nu\sigma}-p_\nu\delta_{\mu\sigma})
                 \gamma_\mu\gamma_\nu\Gamma p_\rho .
\end{split}
\tag{6}
\]

The signs follow directly from the odd product rule: for a Majorana
quadratic, its fermion variation is `(Q chi)^T C M chi`, and
`(gamma_mu gamma_nu)^T C=-C gamma_mu gamma_nu`. The gauge variation has
the plus sign in (5). With the two opposite Fourier momenta, the two
ordinary derivative factors multiply to `+p_mu p_rho`.

There are four choices of `sigma`, ten monomials `p_alpha p_beta` with
`alpha<=beta`, and a full `4` by `4` spinor matrix for each. Thus (6) is
an exact `640` by `61` linear map of the twenty-one normalized gauge
and forty kinetic coefficients. The polynomial convention counts each
monomial once, with its full coefficient; it is not a divided Hessian
convention. All entries are Gaussian integers. The squared response norm
is the sum, over those forty momentum/gauge labels, of the squared
Frobenius norms of their **entire** four by four matrices. The mass norm
below is the corresponding sum over its six curvature labels.

For the mass coefficients the complete response, in the same `g Q`
normalization, is

\[
 \sum_{\mu<\nu}F_{\mu\nu}\,
       \gamma_\mu\gamma_\nu M(0),\qquad
 M(0)=\sum_{\Gamma\text{ in }(1)}
                     (\text{mass coefficient}_{\Gamma})\Gamma .
\tag{7}
\]

Here `M(0)` is the complete zero-momentum matrix of the source's extraction.
The six curvature jets can be varied independently at a point. Equation
(7) has six full spinor matrices and is an exact `96` by `6` map.
The vacuum response is zero and its coefficient is retained.

The unique invariant two-adjoint tensor is the **entire** color identity.
For each spinor matrix in (6) or (7), the full color response is
`I_3 tensor that matrix`. Its squared Frobenius norm is exactly three
times the displayed spinor squared norm. Our squared response norm is
the full color squared norm divided by three, equivalently the squared
norm of its common invariant coefficient.
No physical color is selected. The supplied matrix data also lists the
entire `6624` by `68` color-replicated map, including its vacuum column.
With an unnormalized full-color squared norm, the aggregate squared-norm
constants in (14) and (16) are respectively `13/144` and `1/72` instead;
the coefficientwise squared-norm constant becomes `1/32`. All subsequent
response norms use the full-color squared norm divided by three, as
declared here.

## 3. The exact kernel and an analytic Gram calculation

In (6) the following two complete coefficient lists have zero response:

1. Every diagonal normalized gauge coefficient is one, each coefficient
   of `gamma_rho nabla_rho` is one, and every other coefficient is zero.
2. The normalized entries `(01,23),(02,13),(03,12)` are respectively
   `1,-1,1`, and every other coefficient is zero.

For the first list, `gamma_mu gamma_nu gamma_mu=-gamma_nu` and
`gamma_mu gamma_nu gamma_nu=gamma_mu` cancel the vector terms in (6).
The remaining triple-gamma terms cancel by symmetry of the two momenta.
For the second, the complete antisymmetry of the four coordinate indices
cancels their symmetric momentum product. Neither list is discarded.

Anchor the canonical coefficient at the already existing coefficient
of `gamma_0 nabla_0`. Anchor the orientation-odd coefficient at the
already existing normalized entry `(01,23)`. Subtract from the entire
coefficient list exactly these two multiples of the two lists above.
The resulting two anchor **differences** are zero. There are fifty-nine
remaining differences. The exact action remains the sum of both anchored
terms, all these differences, its vacuum, and its entire remainder.

For complete reproducibility, the twenty-one plane pairs are lexicographic
in `01,02,03,12,13,23`; they have indices `0,...,20`. The next forty
indices list derivative direction `0,1,2,3`, and inside each direction
the ten matrices in (2). The two anchor indices are `21` and `5`.
These indices are coefficient bookkeeping, not spinor components.

The Clifford trace identity

\[
 \operatorname{Tr}_{\rm spin}(\Gamma^\dagger\Gamma')
 =4\,\delta_{\Gamma,\Gamma'}
\tag{8}
\]

for all sixteen ordered Clifford words computes the Gram matrix of (6).
After the two anchor differences have been omitted from this coefficient
calculation, its blocks are as follows. Simultaneous sign changes of
matching rows and columns below only describe the displayed numerical
matrix; they do not act on a physical field.

| Block | Coupled coefficient indices | Matrix type |
|---|---|---|
| 1 | `0,6,11,15,18,20,32,43,54` | The nine by nine matrix in (9) |
| 2–7 | `1,19,33,42`; `2,17,34,52`; `3,14,23,41`; `4,10,24,51`; `7,16,44,53`; `8,13,22,31` | The four by four matrix in (11), up to simultaneous signs |
| 8 | `9,12` | The two by two matrix in (12) |
| 9–16 | `25,48,59`; `26,38,60`; `27,39,50`; `28,36,45`; `29,37,55`; `30,47,56`; `35,46,57`; `40,49,58` | The three by three matrix in (13), up to simultaneous signs |

The first block and its full inverse are

\[
8\begin{pmatrix}
2&0&0&0&0&0&-1&0&0\\
0&2&0&0&0&0&0&-1&0\\
0&0&2&0&0&0&0&0&-1\\
0&0&0&2&0&0&-1&-1&0\\
0&0&0&0&2&0&-1&0&-1\\
0&0&0&0&0&2&0&-1&-1\\
-1&0&0&-1&-1&0&6&-1&-1\\
0&-1&0&-1&0&-1&-1&6&-1\\
0&0&-1&0&-1&-1&-1&-1&6
\end{pmatrix},
\tag{9}
\]

\[
\frac1{192}\begin{pmatrix}
14&1&1&3&3&2&4&2&2\\
1&14&1&3&2&3&2&4&2\\
1&1&14&2&3&3&2&2&4\\
3&3&2&18&5&5&6&6&4\\
3&2&3&5&18&5&6&4&6\\
2&3&3&5&5&18&4&6&6\\
4&2&2&6&6&4&8&4&4\\
2&4&2&6&4&6&4&8&4\\
2&2&4&4&6&6&4&4&8
\end{pmatrix}.
\tag{10}
\]

Its inverse row sums are `1/6,1/6,1/6,13/48,13/48,13/48,5/24,5/24,5/24`.
The other three matrix types and their inverses are

\[
\begin{pmatrix}40&0&-12&-12\\0&40&-12&-12\\
-12&-12&48&8\\-12&-12&8&48\end{pmatrix}^{-1}
=\frac1{2080}
\begin{pmatrix}61&9&15&15\\9&61&15&15\\
15&15&51&-1\\15&15&-1&51\end{pmatrix},
\tag{11}
\]

\[
\left(16\begin{pmatrix}2&1\\1&2\end{pmatrix}\right)^{-1}
 =\frac1{48}\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
\tag{12}
\]

\[
\left(8\begin{pmatrix}6&-1&-1\\-1&6&-1\\-1&-1&6\end{pmatrix}\right)^{-1}
 =\frac1{224}\begin{pmatrix}5&1&1\\1&5&1\\1&1&5\end{pmatrix}.
\tag{13}
\]

Direct multiplication verifies every inverse. The inverse maximum
absolute row sums of (11)–(13) are `5/104`, `1/16`, and `1/32`.
The first is larger than the other row sum `41/1040` of (11).
The entire inverse therefore has maximum absolute row sum `13/48`.
Its largest diagonal is `3/32`, attained in (10).

These identities prove that the fifty-nine columns are independent.
Together with the two explicitly checked null lists, they prove rank
exactly fifty-nine and that **no other local gauge/kinetic direction is
invisible** to (6). They are an analytic proof, in addition to the
complete machine-readable matrix and replay.

The Gram operator is positive because it is the Gram matrix of the full
spinor response. For a positive symmetric matrix, its operator norm is
bounded by its maximum absolute row sum. Apply this to the displayed
inverse and use the ordinary Cauchy–Schwarz inequality in the Gram inner
product. The resulting estimates are

\[
\boxed{
 \sum_{\text{all 59 coefficient differences}}
                |\text{difference}|^2
 \le\frac{13}{48}\,
       \|\text{dimension-four response in }(6)\|^2,
 \qquad
 |\text{each difference}|^2
 \le\frac{3}{32}\,
       \|\text{dimension-four response in }(6)\|^2.}
\tag{14}
\]

One may verify the first inequality without a spectral decomposition:
apply the response map both to the coefficient differences and to
inverse-Gram times those differences. Their scalar product is exactly
the squared Euclidean norm of the differences. Cauchy–Schwarz gives

\[
 \|\text{differences}\|_2^4
 \le \|\text{response}\|^2
       \langle\text{differences},
               \text{Gram}^{-1}\text{differences}\rangle
 \le \frac{13}{48}\|\text{response}\|^2
                              \|\text{differences}\|_2^2.
\tag{14a}
\]

For one coordinate, apply the same argument to its coordinate vector:
the squared norm of the response of inverse-Gram times that vector is
the corresponding inverse-Gram diagonal. This proves the second bound
in (14). Thus this estimate requires no operation on physical field
directions.

## 4. All six mass coefficients and all three retained directions

Every two-gamma matrix is unitary. Equation (8) applied to the six
matrices in (1) therefore gives the exact identity

\[
\begin{split}
 \sum_{\mu<\nu}
  \operatorname{Tr}_{\rm spin}
  [(\gamma_\mu\gamma_\nu M(0))^\dagger
                  \gamma_\mu\gamma_\nu M(0)]
 &=6\operatorname{Tr}_{\rm spin}[M(0)^\dagger M(0)]\\
 &=24\sum_{\Gamma\text{ in }(1)}
                     |\text{mass coefficient}_\Gamma|^2.
\end{split}
\tag{15}
\]

Thus

\[
\boxed{
 \sum_{\text{all six masses}}|\text{coefficient}|^2
 =\frac1{24}\|\text{mass response in }(7)\|^2,
 \qquad
 \sum_{\text{all six masses}}|\text{coefficient}|
 \le\frac12\|\text{mass response in }(7)\|.}
\tag{16}
\]

The full local map, with its two different engineering degrees and the
vacuum column, consequently has rank `6+59=65` on all sixty-eight
coefficients. Its three null directions are precisely the retained
vacuum, canonical combination, and orientation-odd combination.

This controls local coefficients in the declared normal form. It does
not equate a local scalar mass coefficient to the physical separated
current Ward mass, nor prove a root of that physical normalization.
Those questions require the full source/current comparison.

## 5. Nonlinear gauge-covariant completion of the two kernel lists

The zero lists of Section 3 are not accidental cancellations of one
choice of gauge polarization. Their complete leading continuum local
expressions are the canonical massless supersymmetric gauge/kinetic
functional and the orientation-odd curvature density.

For the first, use full non-Abelian `F` and its covariant derivative.
The derivative part of its variation is the expression before Fourier
transformation in (6), with `partial` replaced by the covariant
derivative. The vector terms cancel with the same coefficients as in
Section 3. The triple-gamma term is an integrated derivative plus the
full covariant Bianchi identity. The latter is zero. Every parameter
gradient in the integrated derivative remains a current term.

The variation of the connection inside the full covariant fermion
derivative also produces its cubic gluino term. Here is an algebraic
proof that the canonical term cancels, retaining the complete spinor.
For an arbitrary commuting four-spinor `xi`, Clifford completeness and
(3) give the exact full-matrix identity

\[
\xi\xi^T C
 =\frac14\sum_\mu(\xi^TC\gamma_\mu\xi)\gamma_\mu
  -\frac14\sum_{\mu<\nu}
       (\xi^TC\gamma_\mu\gamma_\nu\xi)\gamma_\mu\gamma_\nu.
\tag{17}
\]

The missing Clifford degrees in (17) have skew `C Gamma`, so their
quadratic commuting-spinor contraction is exactly zero. The complete
Clifford conjugation identity is

\[
 \sum_{\mu=0}^3\gamma_\mu
        \gamma_{\mu_1}\cdots\gamma_{\mu_k}\gamma_\mu
 =(-1)^k(4-2k)\gamma_{\mu_1}\cdots\gamma_{\mu_k}.
\tag{18}
\]

Apply (18) to (17) and multiply on the right by `xi`. The left side is
`sum_mu (xi^T C gamma_mu xi) gamma_mu xi`; the right side is exactly
minus one half of that same full spinor. Hence it is zero. Polarizing
in three commuting spinors proves the symmetric three-spinor Fierz
identity. In the cubic gluino term the antisymmetric adjoint structure
tensor and the three odd gluinos give exactly that symmetric spinor
contraction, with its graded signs. It therefore vanishes. This proves
the nonlinear gauge-covariant cancellation, not merely a scalar spin trace.

For the second list, the actual full continuum identity is

\[
 Q_\xi\operatorname{tr}_{\mathbf2}(F\wedge F)
   =2\operatorname{tr}_{\mathbf2}(D(Q_\xi A)\wedge F)
   =2\,d\operatorname{tr}_{\mathbf2}(Q_\xi A\wedge F),
\tag{19}
\]

using the covariant Bianchi identity. The coefficient is retained even
when a total derivative does not have a globally single-valued primitive.
Neither (19) nor (14) equates the **finite clover** expression to a
topological invariant. The inherited physical clover probe gives

\[
 [t^4]\sum_x\operatorname{tr}_{\mathbf2}
   [F_{01}^{\rm clover}F_{23}^{\rm clover}
    -F_{02}^{\rm clover}F_{13}^{\rm clover}
    +F_{03}^{\rm clover}F_{12}^{\rm clover}]
       =-\frac{13}{128}.
\tag{20}
\]

The verifier independently recomputes this from the complete recorded
oriented-link test. The finite lattice theta variation, the Wilson
curvature/kinetic mismatch, product and Bianchi defects, and parameter
or seam terms are retained in the complete response. Equations
(17)–(19) prove the leading nonlinear completion only.

## 6. The exact interface to a complete blocked output

Take the **entire** C13 normal-form identity at the same step:
vacuum plus all sixty-seven representatives plus its entire remainder.
The latter contains every original-source coefficient, every contact,
all higher retained degrees, curvature-dependent bilinears, finite-volume
artifacts, every winding, and every higher gauge term. This identity
holds at arbitrary values of the full physical fields. Reading a
coefficient does not replace the functional by that coefficient.

Apply the prescribed variation and the local response tests that led
to (6)–(7), with the actual current and thermal terms recorded separately.
By linearity, the exact coefficient identity is

\[
\begin{split}
 \text{response of the 67 representatives}
 ={}&g\,\text{local response of the complete Ward density}\\
 &-g\,\text{local response of the comparison with prescribed }Q_\xi\\
 &-g\,\text{local response of }Q_\xi(\text{entire remainder})\\
 &-g\,\text{local response of the cutoff/cover/current comparison}.
\end{split}
\tag{21}
\]

The comparison with prescribed `Q_xi` is the difference between the
complete transported density Ward operation and `Q_xi` applied to the
complete retained functional. Thus it includes the full moving block
rows, normalized gauge law, original-source shifts and contacts, any
measure-divergence term, and any higher derivative terms of the actual
induced operation. The last line accounts for using a bulk local
coefficient in place of a finite torus response, and for the exact
finite-lattice versus leading representative variation when those tests
are different. If a particular construction proves that this last
comparison is zero for its declared tests, it can use that proof; zero
is not assumed here.

All terms in (21) have the same normalization and all sources until
the indicated coefficient is read. These comparisons are **definitions
by an exact difference**, not hypotheses that a troublesome term vanishes.
A bound on each of their complete local response norms gives a bound
on the left side by the triangle inequality, with the displayed factor
`g` on every term. Equations (14) and (16) then apply to that corrected
response. In particular the requisite datum is a full coefficient or
density bound. A small normalized signed expectation, a single
Schwinger–Dyson identity, or a tested separated Ward ratio does not
supply it. Dividing an induced source functional by its body would
require its own nonvanishing and inverse estimates.

There are two distinct legitimate applications:

- For true cover bulk coefficients, use the inherited cover theorem
  and its complete current/density comparison. The four bulk
  Chern–Simons coefficients have already been excluded as in Section 1.
- For the actual C13 finite-probe coefficients, use their exact full
  remainder in (21). Its response includes the difference between
  that finite prescription and the bulk coefficients. No equivalence
  of those prescriptions is inferred from their number of labels.

The inherited cover theorem is explicitly a **first-step** theorem.
Applying this interface at a later depth requires the actual complete
cover/current comparison at that depth. A formally identical coefficient
family does not extend that first-step theorem.

### An exact control showing why the finite-probe remainder matters

Consider the full gauge-invariant lattice operator

\[
 \sum_x\operatorname{tr}_{\mathbf2}
 \left[U_{x,0}F_{01}^{\rm clover}(x+\hat0)U_{x,0}^{-1}
                              -F_{01}^{\rm clover}(x)\right]^2.
\tag{21a}
\]

Its bulk leading engineering degree is six, so its bulk response of
type (6) is exactly zero. Evaluate the **existing** C13 coefficient
probes on this full operator. In those tests all link matrices commute
with their common generator, so their adjoint transport in (21a) is
exactly trivial. Let `L_p` and `M_p` be the complete clover integer
flux sums already used in the source's equations (6)–(7). Its two
test coefficients are therefore exactly

\[
\begin{split}
 [t^2](21a)&=-\frac1{32}\sum_x
                         [L_{01}(x+\hat0)-L_{01}(x)]^2,\\
 [t^4](21a)&=\frac1{384}\sum_x
          [L_{01}(x+\hat0)-L_{01}(x)]
          [M_{01}(x+\hat0)-M_{01}(x)].
\end{split}
\tag{21b}
\]

For its first physical probe, `[t^2](21a)=-45/4`; for the recorded
quartic probe, `[t^4](21a)=77/32`. The complete twenty-one responses
and all twenty-one extracted coefficients are in the matrix data.
Because the first twenty probe rows annihilate precisely the
orientation-odd gauge list, the nonzero quadratic response proves that
this finite extracted gauge list is not that list. The operator has no
fermions, so its canonical kinetic anchor is zero. Its finite extracted
coefficients consequently have a nonzero response (6), although its
true bulk response of that degree is zero. The complete remainder in
its exact C13 decomposition supplies precisely the opposite response.

This is a full gauge-covariant operator and a calculation of the
prescribed coefficient tests. It imposes no restriction on an integrated
field or source. It proves that omitting the remainder price from (21)
would make the proposed inference false. It does not assert that a
particular physical renormalization step generates (21a) with a large
coefficient.

Consequently (21) is not a claim that small supersymmetry breaking alone
proves irrelevant contraction. It states precisely which complete
remainder and transport estimates make supersymmetry useful for the
coefficient reset.

## 7. Original-coupling activity budgets and the renormalization benefit

Use the complete representative norms already proved in the accepted
C13 extraction, with its support exponent `a>0`, full retained radius
two, coarse analytic radius `rho>0`, and all original-source radii:

\[
24e^a,\qquad216e^{3\rho+2a},\qquad1250e^{12\rho+17a}
\tag{22}
\]

for each mass, kinetic, and original gauge representative, respectively.
The vacuum and both anchored terms remain separately in the exact
functional, as do the complete higher and original-source remainders.

Among the fifty-nine nonzero possible differences there are thirty-nine
kinetic coordinates, six diagonal gauge coordinates, and fourteen
off-diagonal gauge coordinates. Apply (4), (14), (16), (22), and the
ordinary Cauchy–Schwarz inequality to this **entire finite local part**:

\[
\boxed{\begin{split}
\|\text{all six mass terms and all 59 local differences}\|
\le{}&12e^a\,\|\text{corrected mass response}\|\\
&+\sqrt{\frac{13}{48}}
\sqrt{39\,216^2e^{6\rho+4a}
       +\frac{62\,1250^2}{g^4}e^{24\rho+34a}}
       \,\|\text{corrected dimension-four response}\| .
\end{split}}
\tag{23}
\]

The corrected responses are the left side of (21), so they are in
`g Q` normalization. The integer `62=6+4*14` pays the squared
`1/g^2` and `2/g^2` prices of all original gauge coefficients. The
integer `39` retains every other kinetic coordinate. This is the
physical activity estimate; the dimensionless number `13/48` alone
would not be one.

For example, let a specified next-step local forcing budget be `epsilon`.
It is sufficient that the corrected response norms obey

\[
\begin{split}
 \|\text{corrected mass response}\|&\le\frac{\epsilon}{24e^a},\\
 \|\text{corrected dimension-four response}\|
 &\le\frac{\epsilon}{2}
       \sqrt{\frac{48}{13}}
       \left(39\,216^2e^{6\rho+4a}
          +\frac{62\,1250^2}{g^4}e^{24\rho+34a}\right)^{-1/2}.
\end{split}
\tag{24}
\]

If the four bounds on the right side of (21) are quoted in physical
`Q` normalization, their sum must instead be at most the corresponding
right side of (24) **divided by `g`**. The inverse powers of `g` in
(23) are not absorbed into a constant. At small positive `g` the
gauge-coefficient forcing requires a correspondingly stronger Ward
response budget.

Equations (23)–(24) give a quantitative use of supersymmetry in the
same normal-form step: one complete corrected local Ward bound controls
all local mass and anisotropy/extra-Clifford forcing coordinates, while
canonical normalization, orientation-odd coefficient and vacuum keep
their own flows. They do not control the full irrelevant remainder,
whose contraction, source weights, covariance gap and actual conditional
body admission remain the open obligations of Issue 146 and its inputs.

## 8. Exact evidence and scope

[verify_ward_coercivity.py](verify_ward_coercivity.py) reconstructs every
entry from the displayed variation and literal source Clifford matrices.
[ward_matrix_data.json](ward_matrix_data.json) contains every complex
matrix entry, every coefficient/row label, both null lists, the complete
color replication, all Gram blocks and their rational inverses. Unlisted
entries in its sparse arrays are explicitly zero.

The replay checks the complete left inverse on all sixty-one columns,
both Gram inverse identities, all six mass columns, all sixteen Clifford
words and all 256 entries of the symmetric Fierz tensor. Negative
controls detect a mismatched relative gauge/kinetic normalization
(squared response `96`), a missing tensor kinetic term (squared response
`48`), and each omitted mass matrix (squared response `24`). The exact
canonical, orientation-odd and vacuum null directions demonstrate why
an estimate of every coefficient by the Ward response would be false.
The actual finite-clover control (20) prevents upgrading the bulk theta
cancellation to an exact finite-lattice statement. The complete
finite-extraction control (21a)–(21b) detects the separate error of
identifying C13's finite-probe coordinates with bulk coordinates.

The analytic identities (6)–(24), rather than a floating point singular
value calculation, prove the stated finite-dimensional conditioning.
The code uses exact rational and Gaussian-integer arithmetic and checks
the pinned source bytes. It supplies no missing physical uniformity.
There is no Lean declaration or Lean build for this packet; no formal
verification is claimed. Separate AI scope review is required before
submission. Frozen criteria, route totals and scores are unchanged.
