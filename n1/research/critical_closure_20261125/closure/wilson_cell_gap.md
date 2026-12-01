# The complete first Wilson block: an intrinsic gap and a uniform analytic inverse

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: GPT-6 Astra Pro, `closure_research` agent. Task: Issue #69.
The `source_audit` agent contributed the inverse-locality argument in
Section 5; its mathematical acceptance is reviewed by the separate
`mass_research` agent. The `source_audit` agent reviews Sections 1--4.
Scientific input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.
Regulator route: Wilson--Majorana. Bounded continuation of C15; no
milestone completion or score change is claimed.

## 1. The original operator and the assertion

Use exactly `D_W(m)`, `Q`, `L`, `G`, the oriented measure and source
normalization of
[exact_blocking.md, Sections 1 and 3](../../stage30_20261124/wilson/exact_blocking.md).
In particular,

\[
 D_W(m)=m+4-\frac12\sum_{\mu=0}^3
  [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger],\qquad
 L=D_W(m)+Q^\dagger Q,\qquad G=L^{-1}.
 \tag{1}
\]

Every `T_mu` is the original adjoint parallel shift, including the
prescribed temporal spin sign. The average `Q` uses all 81 fine sites,
the increasing-coordinate root paths and the exact weight `1/9`.
There are twelve spinor-color coordinates at each site. No field is
projected out of the Gaussian integral.

Use the adjoint plaquette bound `delta` already used in
[global_stabilized_majorana_reference.md, equation (18)](../../stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md).
Here it is required only for plaquettes entirely within one original
three-by-three-by-three-by-three cell:

\[
 \|1-\operatorname{Ad}U_p\|\le\delta.
 \tag{2}
\]

No bound is imposed on links in a global gauge or on the plaquettes
crossing a cell boundary. All matrix norms in this note are Hilbert
operator norms, unless an explicit finite sum is displayed.

For every compatible finite torus, all real compact links obeying (2),
every allowed holonomy and real `m`,

\[
 \boxed{\displaystyle
 \operatorname{Re}L\ \ge\
       (m+\tfrac12-10\delta)\,1+\tfrac12Q^\dagger Q.}
 \tag{3}
\]

Consequently, on the explicit signed-mass/curvature domain

\[
                  |m|+10\delta\le\frac14,
 \tag{4}
\]

the entire nonnormal fine operator is invertible and

\[
                       \|G\|\le4.                 \tag{5}
\]

The flat first-block specialization of (3) is
`Re L >= (m+1/2)1+(1/2)Q^dagger Q`. This is stronger than the
older all-compact estimate `Re L >= (1/1296+m)1`, but its intrinsic
curvature hypothesis must remain attached. The separate tree estimate
in this packet treats the unrestricted compact fields.

## 2. The full cell calculation

The derivative part of (1) is anti-Hermitian. Thus its complete real
quadratic form, with no spinor restriction, is

\[
 \operatorname{Re}\langle\psi,L\psi\rangle
 =m\|\psi\|^2+\frac12\sum_{x,\mu}
       \|T_\mu\psi(x)-\psi(x)\|^2+\|Q\psi\|^2.
 \tag{6}
\]

Discard only the nonnegative terms whose links join different cells.
The boundary terms, including temporal seams, remain part of the
original operator. Their omission from a lower bound does not modify
the operator or the integration domain.

Gauge-transform within each cell by the same increasing-coordinate
root paths that define `Q`. All its transports then cancel exactly,
and `Q^dagger Q` on the cell is the projection onto constants. At an
adjoint-flat cell, every internal link becomes the identity. The
one-dimensional internal Wilson form is the exact matrix

\[
 \frac12\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
 \tag{7}
\]

Its three orthonormal eigenvectors and eigenvalues are

\[
 \begin{array}{c|c}
 (1,1,1)/\sqrt3&0\\
 (1,0,-1)/\sqrt2&1/2\\
 (1,-2,1)/\sqrt6&3/2.
 \end{array}
 \tag{8}
\]

On all 81 sites, tensor the four complete eigenvector lists and add
the four copies of (7). Exactly one spatial eigenvector is constant.
Every other eigenvalue is at least `1/2`. Color and spin are tensor
identities throughout. Therefore

\[
 \frac12\sum_{\substack{x,\mu\\
                         (x,x+\hat\mu)\ \mathrm{internal}}}
          \|\psi(x+\hat\mu)-\psi(x)\|^2
       \ge\frac12(\|\psi\|^2-\|Q\psi\|^2).
 \tag{9}
\]

Adding `||Q psi||^2` gives precisely the flat version of (3).
The calculation uses the whole Neumann cube, rather than a retained
subspace or a physical massless inverse.

## 3. Every internal curvature error and the exact constant ten

Write a site in the cell as `r` in `{0,1,2}^4`. For an internal positive
edge in direction `mu`, its transformed link is the loop obtained by
joining the two increasing-coordinate root paths. Move the added
`mu` step left past each later-coordinate step in the first path.
The exact product contains

\[
                         \sum_{\nu>\mu}r_\nu
 \tag{10}
\]

conjugated internal plaquettes. This is an exact non-Abelian word
identity. Each exchange of adjacent `nu,mu` steps introduces their
oriented plaquette; the connecting paths conjugate it by unitary
transports. Telescoping the product under (2) gives

\[
       \|\operatorname{Ad}U^{\rm local}_{r,\mu}-1\|
                  \le\delta\sum_{\nu>\mu}r_\nu.
 \tag{11}
\]

The same higher-coordinate sum occurs for the incoming internal edge
in direction `mu`. The number of incident internal edges in that
direction is `1+1_{r_mu=1}`. The diagonal of the internal Wilson
Laplacian is unchanged; each off-diagonal difference has norm at most
one half the right side of (11). Its block row sum is therefore at most

\[
 \frac\delta2\sum_{\mu=0}^3
       (1+\mathbf1_{r_\mu=1})\sum_{\nu>\mu}r_\nu.
 \tag{12}
\]

For clarity, the maximum in (12) is evaluated explicitly. Its inner
sum is maximized in `r_0` by `r_0=1`, and then in `r_3` by `r_3=2`.
For `r_1,r_2=0,1,2`, the remaining nine exact values are

\[
 \begin{array}{c|rrr}
 r_1\backslash r_2&0&1&2\\\hline
 0&8&13&14\\
 1&12&18&20\\
 2&12&17&18
 \end{array}.
 \tag{13}
\]

The maximum is twenty, attained at `(1,1,2,2)`. The block column
bound is the same because this difference is Hermitian. The block
Schur estimate thus gives norm at most `10 delta`. Combining with
(9) proves (3). No small global link representative or commuting
plaquette assumption has entered the proof.

## 4. The complete source shift and conditional Wick coefficients

Let `u=GQ^dagger phi`, with arbitrary full coarse spinor `phi`.
Equations (1) and (3) give

\[
 (m+\tfrac12-10\delta)\|u\|^2+\frac12\|Qu\|^2
 \le\operatorname{Re}\langle Qu,\phi\rangle
 \le\|Qu\|\,\|\phi\|.
 \tag{14}
\]

Complete the ordinary real square on the right:

\[
 (m+\tfrac12-10\delta)\|u\|^2
  +\frac12(\|Qu\|-\|\phi\|)^2
                        \le\frac12\|\phi\|^2.
 \tag{15}
\]

Whenever `m+1/2-10 delta>0`,

\[
 \|GQ^\dagger\|\le(1+2m-20\delta)^{-1/2},\qquad
 \|\sqrt3\,GQ^\dagger\|\le
                       \sqrt{\frac3{1+2m-20\delta}}.
 \tag{16}
\]

The second factor is the actual mean in the original blocking identity;
it is not absorbed into a new field normalization. At `m=delta=0`,
`||GQ^dagger||<=1` and the bound for the physical mean is `sqrt(3)`.
No canonical coefficient-row contraction below one follows from this
Hilbert bound.

The original source/contact formula remains exactly

\[
 3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
 \exp\left[-\frac12\chi^TC(3-3QGQ^\dagger)\chi
      +\sqrt3\eta^TFGQ^\dagger\chi
      -\frac12\eta^TFGC^{-1}F^T\eta\right].
 \tag{17}
\]

Every row of `F`, every contact and every saturated coefficient remains.
For any even list of `2n` linear fine-field rows, the normalized
conditional Gaussian coefficient is the Pfaffian of their complete
`GC^{-1}` pairing matrix. The Gram determinant inequality and
`||C^{-1}||=1` bound its absolute value by

\[
       \|G\|^n\prod_{i=1}^{2n}\|F_i\|
       \le4^n\prod_{i=1}^{2n}\|F_i\| \quad\hbox{under (4)}.
 \tag{18}
\]

Indeed factor the pairing matrix using the polar decomposition of
`GC^{-1}`. Each of its two Gram-vector lists has row norm at most
`sqrt(||G||)||F_i||`. Its determinant is bounded by
`||G||^(2n) product_i ||F_i||^2`; the square of the Pfaffian is that
determinant. This bound retains every degree without a Wick-pairing
factorial. It concerns the lifted conditional Gaussian, with its fine
Pfaffian retained in (17). It does not divide by the physical partition
function or prove physical critical-source integrability.

## 5. A joint complex-link domain and distance bound

This section proves a uniform pointwise holomorphic inverse bound. It
does not assert the stronger rooted sum of all Taylor coefficients used
by C15.

At any real base obeying (4), continue each fine fundamental link by
its original Pauli exponential, with independent components
`|z_{e,k}|<1/2048`. Continue a reversed transport by the inverse word,
not by complex conjugation of `z`. An adjoint link factor has norm at
most `exp(3/2048)`. A `Q^dagger Q` entry follows at most sixteen
forest edges; its complete block row and column sums on the real
base are one.

Let `d(x,y)` be the original periodic nearest-neighbor distance. Conjugate
the full operator by the diagonal positive multiplier
`exp(d(x,y)/256)`, with `y` fixed. A nearest-neighbor Wilson hop has
spin projector norm one and changes the distance by at most one.
There are eight such hops in a row. A forest-block entry changes the
distance by at most eight. The difference from the real unweighted
operator has block row and column bounds at most

\[
 \begin{split}
 &8\left(e^{1/256+3/2048}-1\right)
                  +\left(e^{8/256+48/2048}-1\right)\\
 &\qquad\le\frac{88}{2037}+\frac7{121}
       =\frac{24907}{246477}<\frac18.
 \end{split}
 \tag{19}
\]

The first inequality uses only `e^t-1<=t/(1-t)` for `0<=t<1`.
The fine lift has real-base inverse norm at most four by (5).
The resolvent Neumann series therefore converges uniformly after this
complex continuation and weighting. Its inverse norm is at most eight.
For every complete spinor-color block,

\[
 \boxed{\displaystyle
       \|G(x,y;z)\|\le8e^{-d(x,y)/256},
                    \qquad |z_{e,k}|<1/2048.}
 \tag{20}
\]

This is uniform in the finite volume, allowed holonomies, temporal seam,
and all real base fields satisfying (2),(4). All compact links and all
81 cell sites are present. Holomorphic dependence follows from the same
finite-matrix inverse series. The coefficient of any finite multi-index
`alpha` consequently obeys the individual Cauchy estimate

\[
       \|[z^\alpha]G(x,y;z)\|
             \le8\,2048^{|\alpha|}e^{-d(x,y)/256}.
 \tag{21}
\]

Summing (21) over an extensive set of independent link coordinates is
not justified by this bound. The intrinsic connected-support and complete
source coefficient estimates must still be established in their own norm.

## 6. What this repairs and what remains

Equations (3),(19),(20) supply a concrete first-step reference estimate
with a signed-mass margin and explicit positive analytic/locality scales.
The stronger flat gap follows from the full cell spectrum, and the
curved extension has an exact, volume-independent loss `10 delta`.
This can replace the old first-step GOOD-region gap in a later argument
only after that argument's constants and hypotheses are recomputed.

The actual later reference is `D_j`, not `D_W`. Its Hermitian part need
not be the nearest-neighbor Wilson form (6). Neither (3) nor (20) may
therefore be imported at later depths by renaming the operator. The
separate repeated-mass calculation in this packet exhibits precisely
why the later signed mass and normalization require their own control.
The complete output-to-next-input norm, critical normalized sources,
interacting trajectory, and C15 remain open.

## Verification and review

`verify_wilson_cell_gap.py` checks all 81 tensor eigenvectors of the
complete cell matrix over exact rational arithmetic; every one of the
216 internal edge paths and all 324 required non-Abelian plaquette
swaps; all 81 row budgets; and the exact rational inequality in (19).
Those finite checks verify the stated finite identities. Uniformity in
volume and the gauge field follows from (6)--(20), not from sampling.
The separately attributed AI scope reviews are supplied by the
`source_audit` agent for Sections 1--4 and by the `mass_research` agent
for Section 5. These are internal AI reviews, not external human
refereeing or formal verification.
