# Every native cell has at most twelve low kinetic modes at the inverse-square block scale

## Scope and original operators

Wilson–Majorana, continuation of PR #293. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/rg_research`; `/root` supplied
the explicit heat-trace rank criterion. Distinct internal AI review is
recorded separately. Keep the native corner average, its hard ordered
gauge products, the original time-antiperiodic seam, all four spin
components, the full source algebra and the scalar Gaussian contact.

Use `b=3^j`, `j>=1`, `b|N`, and the inherited operator

\[
L_b=D_W(m)+\frac{2}{b-1}Q_b^\dagger Q_b.
\tag{1}
\]

The native average has three color outputs per cell and acts identically
on the four spin components. Its rows have the original coefficients
`b^{-2}`. The exact normalized kernel and physical dilation remain
those in `exact_blocking.md`, equations (9)–(10).

The November source interface is
`YM.QCD.Grass.push` in
`yang-mills-group/OpenAI-QCD-20261104` at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`,
`proof/YM/QCD/Grass/Schur.lean`, lines 57–78. Its hypothesis
`IsUnit H.det` applies only to the block being eliminated; its test
`x` is an arbitrary element of the complete Dirac Grassmann algebra.
The proof uses determinant-one shears, invariance of partial Berezin
integration, and the full source transform. We read those hypotheses
as the supplier interface. The real-adjoint Majorana calculation
below separately proves the inverse bound, orientation and Pfaffian
border; it does not identify a Dirac determinant with a Majorana
Pfaffian or assert a Lean build of this adaptation.

On a single original `b^4` cell, write `H` for the **color** covariant
Neumann Laplacian whose form is

\[
\langle v,Hv\rangle
=\sum_{\substack{\{x,y\}\text{ internal nearest-neighbor bond} }}
 \|v_x-\operatorname{Ad}(U_{x\leftarrow y})v_y\|^2.
\tag{2}
\]

Each unoriented internal bond is counted once. The Neumann prescription
omits crossing bonds from this comparison form, while the physical
Wilson operator in (1) retains every bond. Thus its diagonal degree
is the number of neighbors inside the cell, between four and eight;
it is not the principal Dirichlet restriction used by PR #196.
The real symmetric matrix `H` is spin independent. Its zero-link scalar
version is denoted `H_0` only in the heat-kernel comparison below.

**Unconditional conclusion.** On every original compact gauge field,
at most three color eigenvalues of `H` lie in `[0,1/(8b^2)]`.
There are at most twelve such modes after retaining all four spins.
The complete original `L_b` can therefore be reduced exactly to those
at most twelve modes per cell with a high-mode inverse bounded by
`32 b^2` whenever `|m|<=1/(32b^2)`. No curvature hypothesis is needed.
This does not bound the resulting low-mode Schur inverse or its signed
partition. In particular it does not complete a multiscale induction.

## 1. Diamagnetic heat trace with the actual Neumann boundary

Let `K=8I-H` and `K_0=8I-H_0`. The diagonal block of `K` at a vertex
is `(8-degree(x))I`, with a nonnegative scalar coefficient. Every
off-diagonal nonzero block is an orthogonal adjoint parallel transport.
For a length-`n` walk, including repetitions at a vertex, the norm of
the matrix product is no greater than the product of these nonnegative
scalar weights. The complete walk expansion consequently gives

\[
\|(K^n)_{xy}\|\le (K_0^n)_{xy},\qquad n=0,1,2,\ldots.
\tag{3}
\]

This retains arbitrary noncommuting holonomies. Finite-dimensional
absolute convergence of the exponential series gives, for every `t>=0`,

\[
\begin{aligned}
\|(e^{-tH})_{xy}\|
&=\left\|e^{-8t}\sum_{n=0}^\infty\frac{t^n}{n!}(K^n)_{xy}\right\|\\
&\le e^{-8t}\sum_{n=0}^\infty\frac{t^n}{n!}(K_0^n)_{xy}
=(e^{-tH_0})_{xy},\\
\operatorname{Tr}e^{-tH}&\le3\operatorname{Tr}e^{-tH_0}.
\end{aligned}
\tag{4}
\]

The trace on the last line on the left is over all cell sites and
three adjoint colors. The factor three is exactly the color dimension.
No spin factor is suppressed from the later full-operator claim.

The one-dimensional scalar path graph with `b` sites has Neumann
eigenvalues `4 sin^2(pi k/(2b))`, `k=0,...,b-1`. For verification its
eigenvectors are `cos[pi k(x+1/2)/b]`; direct insertion at interior
sites and the two endpoint degree-one rows gives those eigenvalues.
The four-dimensional scalar operator is their tensor sum, so

\[
\operatorname{Tr}e^{-b^2H_0}
=\left[\sum_{k=0}^{b-1}
 e^{-4b^2\sin^2(\pi k/(2b))}\right]^4.
\tag{5}
\]

For `0<=x<=pi/2`, concavity of sine gives `sin x>=2x/pi`.
Also `k^2>=k` for nonnegative integers. Equations (4)–(5) imply

\[
\begin{aligned}
\operatorname{Tr}e^{-b^2H}
&\le3\left[\sum_{k=0}^{b-1}e^{-4k^2}\right]^4\\
&\le3\left[\sum_{k=0}^\infty e^{-4k}\right]^4
=\frac3{(1-e^{-4})^4}
<3\left(\frac{50}{49}\right)^4
<\frac72.
\end{aligned}
\tag{6}
\]

Both strict constants admit rational certificates:

\[
e^4>\sum_{n=0}^7\frac{4^n}{n!}
=\frac{16319}{315}>50,\qquad
\frac72-3\left(\frac{50}{49}\right)^4
=\frac{2853607}{11529602}>0.
\tag{7}
\]

If four eigenvalues of `H` were at most `1/(8b^2)`, their contribution
to the same trace would be at least

\[
4e^{-1/8}\ge4(1-1/8)=\frac72,
\tag{8}
\]

contradicting (6). This proves the claimed rank bound, including the
threshold itself. It is an all-field analytic statement for every `b`;
it is not inferred from a finite diagonalization.

## 2. Exactly what the original average must detect

Let `P` be the spectral projection of the color matrix (2) onto
`[0,1/(8b^2)]`, extended identically over the full spin space. This
projection is an analysis of the original links, not a change of the
action, of `Q_b`, or of its contact. It has rank at most twelve in the
full cell space. On its orthogonal complement,

\[
H\succeq\frac1{8b^2}(I-P).
\tag{9}
\]

When the cell has a nonempty low subspace, suppose its **actual** native
average satisfies, for a specified `0<sigma<=1`,

\[
P Q_b^\dagger Q_b P\succeq\sigma^2 P.
\tag{10}
\]

This is a test of at most three color modes. It requires injectivity on
the entire low subspace; a nonzero eigenvalue of `Q_b P Q_b^dagger`
alone does not establish it. When the low subspace is empty, (9)
directly gives the stronger kinetic lower bound `1/(16b^2)` below.

For the nonempty case decompose a cell vector as `v=Pv+(I-P)v`.
Coisometry of the unchanged native `Q_b` implies `||Q_b||=1`, and (10)
therefore gives

\[
\sigma\|Pv\|\le\|Q_bv\|+\|(I-P)v\|.
\tag{11}
\]

Put `a=1/(16b^2)` and `gamma=2/(b-1)` for the two coefficients in the
following calculation only. Weighted Cauchy–Schwarz gives

\[
\begin{aligned}
\sigma^2\|Pv\|^2
&\le(\|Q_bv\|+\|(I-P)v\|)^2\\
&\le(\gamma\|Q_bv\|^2+a\|(I-P)v\|^2)(\gamma^{-1}+a^{-1}),\\
\|v\|^2
&\le(\gamma\|Q_bv\|^2+a\|(I-P)v\|^2)
\frac{a+\gamma(1+\sigma^2)}{a\gamma\sigma^2}.
\end{aligned}
\tag{12}
\]

Combining this with (9), and summing over the original disjoint
cells while retaining all crossing Wilson bonds as nonnegative terms,
proves that a common overlap margin (10) gives

\[
\boxed{
\operatorname{Re}L_b\succeq
\left[m+
\frac{\sigma^2}{16b^2(1+\sigma^2)+(b-1)/2}\right]I
\succeq\left[m+\frac{\sigma^2}{33b^2}\right]I .}
\tag{13}
\]

For the last inequality use `sigma<=1` and `(b-1)/2<=b^2`.
For a common bound smaller than one on nonempty cells, empty cells
also satisfy (13). This leaves the overlap requirement explicit rather
than inferring it from the low-mode count.

The witness in `coherent_gap_sharpness.md` explains why a block-size-independent
positive all-field overlap margin is impossible. Normalize its restriction to
one cell to unit norm. Its internal Neumann kinetic energy is

\[
\langle\psi,H\psi\rangle
=\frac{4(b-1)\sin^2(\pi/b)}{b^4}.
\tag{14}
\]

By (9), `||(I-P)psi||^2` is at most
`32(b-1) sin^2(pi/b)/b^2`, which is less than `320/b^3`.
Since `Q_b psi=0`, (11) in the reverse direction on this vector gives,
for `b>=9`, the necessary upper bound

\[
\sigma^2\le\frac{320}{b^3-320}
\tag{15}
\]

on any admissible overlap constant in (10). If the overlap is not
injective, its best constant is already zero. Equation (15) shows
quantitatively that the missing issue is the alignment of the native
average with a small low-energy sector, not the number of modes in it.

## 3. A gapped high block on every original gauge field

Take the direct sum of the cell projections `P` on the complete fine
lattice. Its rank is at most `12(N/b)^4`. No overlap hypothesis (10)
is needed in this section. The sum of the internal forms is bounded
above by the complete Wilson difference form. Consequently

\[
\operatorname{Re}\big[(I-P)L_b(I-P)\big]
\succeq\left[m+\frac1{16b^2}\right](I-P).
\tag{16}
\]

For `|m|<=1/(32b^2)`, the restriction to `Ran(I-P)` is invertible and
obeys

\[
\boxed{\ \|L_{b,hh}^{-1}\|\le32b^2.\ }
\tag{17}
\]

Here `h` indicates that restricted high space and `l` the original
low space; they are not new physical field species. In particular
every gauge field in the original compact integration is covered.
The same estimate holds for the adjoint. The source's narrower
original mass cap can be intersected with this interval if needed.

The spectral projections are real and spin independent. Choose a real
orthonormal site-color basis separately in each cell and use it on all
four spin components. Its determinant on the full Majorana space is
the fourth power of an orthogonal determinant, hence exactly one.
This respects the original charge form `C`, its Pfaffian orientation
and `gamma_5`. The low and high dimensions are multiples of four;
ordering those complete spin blocks introduces no odd interchange.

## 4. Exact elimination with the complete physical source border

In the preceding basis put `A=C L_b` and retain an even ordered list
of `2k` original fine source rows in the matrix `R`. A coefficient
with an odd total number of fine rows vanishes in the even fine
Gaussian, so no odd-dimensional Pfaffian is assigned a new meaning.
All rows, including gauge-dependent
ones and the original retained-coarse-field couplings, can be included
in the same formula. Partition only their columns into high and low:

\[
A=\begin{pmatrix}A_{hh}&A_{hl}\\-A_{hl}^T&A_{ll}\end{pmatrix},
\qquad R=(R_h\ R_l).
\tag{18}
\]

The inverse of `A_hh=C_h L_(b,hh)` exists by (17). A block triangular
shear of determinant one gives the exact **oriented** identity

\[
\boxed{
\frac{\operatorname{Pf}\begin{pmatrix}A&R^T\\-R&0\end{pmatrix}}
 {\operatorname{Pf}C}
=\frac{\operatorname{Pf}A_{hh}}{\operatorname{Pf}C_h}
\frac{\operatorname{Pf}\begin{pmatrix}
A_{ll}+A_{hl}^T A_{hh}^{-1}A_{hl}&
(R_l-R_h A_{hh}^{-1}A_{hl})^T\\
-(R_l-R_h A_{hh}^{-1}A_{hl})&R_h A_{hh}^{-1}R_h^T
\end{pmatrix}}
 {\operatorname{Pf}C_l}.}
\tag{19}
\]

The lower-right block in (19) is the complete contact generated by
the eliminated high modes. It must not be discarded. The low block
equals `C_l[L_(b,ll)-L_(b,lh)L_(b,hh)^(-1)L_(b,hl)]`.
Every saturated coefficient survives when this low block is singular:
(19) divides only by the proven gapped high block. Empty low spaces
and empty source lists use Pfaffian one in zero dimensions.

The high normalized Pfaffian is positive. Its restriction retains
charge transposition and `gamma_5` Hermiticity, and the straight
homotopy to the identity stays accretive by (16). Its normalized square
is the nonzero real determinant, and its value at the identity is one.
This orientation statement applies only to this high factor; the low
Schur factor keeps its actual sign and zeros.

The original charge matrix is unitary and skew. The real orthonormal
site-color change of basis above preserves this property, hence
`||C_h^{-1}||=1` and `||A_hh^{-1}||=||L_(b,hh)^{-1}||`.

For explicit finite source prices, the original stencil and pin give
`||L_b||<=14` on the mass interval of (17). Thus the transformed rows
and complete contact obey

\[
\begin{aligned}
\|R_l-R_h A_{hh}^{-1}A_{hl}\|
&\le\|R_l\|+448b^2\|R_h\|,\\
\|R_h A_{hh}^{-1}R_h^T\|
&\le32b^2\|R_h\|^2.
\end{aligned}
\tag{20}
\]

When the coarse couplings are read as rows, keep the original bare
coarse factor `exp[-chi_b^T C chi_b/(2c_b)]` outside these
source-border contractions, together with the unchanged scalar
multiplier `c_b^{6V_b}`. The full generating polynomial also includes
every newly generated contact in (19). Keeping the
original twelve coarse coordinates per cell in addition to the low
fine coordinates leaves at most twenty-four coordinates per cell
before the remaining integrations. This is an exact order of finite
Berezin integration, not a regulator with added degrees of freedom.
All original fields are still eventually integrated, and the gauge
law has not been changed or replaced by the high Pfaffian alone.

## 5. Prior work, applicability, and the first remaining estimates

PR #196 already supplied a general covariant **Dirichlet** heat count
`C(1+L sqrt(theta))^4` for low projections of a kinetic sign test, a
positive lift, and exact retained-defect identities. Those results
remain attributed to their authors. This note supplies the explicit
three-color bound for the native **Neumann** block at `1/(8b^2)`,
tests the unchanged native average on precisely those modes, and
eliminates the original high compression with no positive lift.
The Schur identity itself is standard and follows by the displayed
shear; the new supplier is the unconditional high-block gap with its
bounded retained dimension and actual-average overlap condition.

The projection `P` can change rank when an eigenvalue meets its
threshold. This proof makes no analytic gauge-derivative claim for
that varying decomposition. The source identity (19) is pointwise
and basis independent; it evaluates the original fixed-module source
coefficient before any gauge integration. This note does not identify
its varying-rank residual coordinates with one fixed retained
Grassmann module across gauge fields. Using them as a new integrated
iteration would require an explicit measurable sector decomposition
and compatible coordinate transitions in addition to derivative
control. An all-depth construction still requires
control of the actual low Schur matrix, its current and source
coefficients, a gauge-compatible regularity treatment of that
decomposition, and the complete signed normalization on the tuned
trajectory. Neither a low-rank count nor positive high factor proves
those requirements. No new milestone or score is claimed.

The finite replay checks uniformization walk identities, exact
rational constants, spin/color multiplicities, the overlap estimate
and oriented source borders, including singular low blocks and their
saturated sources. The proof (3)–(8) supplies the all-field rank bound;
finite fixtures are not substituted for it. No physical Haar
integration or Lean build is claimed.

## Immutable antecedents

- PR #293 at `959d2f934e23b7d6f068c6b246a52325e4cc9261`,
  `n1/research/november_nested_source_relay_20261202/README.md`,
  sections 1–3 and its literal `verify_nested.js` path algorithm.
- `2bc49aaff6fcbe8e9540c05a3938772989327073`,
  `n1/research/stage30_20261124/wilson/exact_blocking.md`, sections
  3–5; `wilson/fine/gap_and_locality.md`, equations (1), (3), (5).
- PR #196 at `b8aad8f5efdb52d48aed070e69dc8ea422973635`,
  `n1/research/stage45_wilson_defect_modes_20261128/defect_island_elimination.md`,
  first section's Dirichlet count and the complete defect/source formulas.
- PR #291 at `85540dd05d14b644c768c89a50e456609d66831b`,
  `n1/research/november_c14_local_cofactor_20261202/local_low_modes_and_gram.md`,
  section 1, for the distinct original singular-mode overlap estimate.

The companion source manifest pins these exact blobs. The replay is
`python3 -I -B verify_cell_low_modes.py --json` in this packet directory.
