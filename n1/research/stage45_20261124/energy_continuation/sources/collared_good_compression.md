# Actual grouped good-region compression with an explicit collar

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, source agent. Parent: Issue 72.
Input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.
Independent AI review is required. No criterion changes are claimed.

This proves a conditional inverse for the actual good-region compression
of the grouped matrix, uniformly over all compact fields outside a fixed
collar. The full rough-region integral is retained in
[rough_berezin_attachment.md](rough_berezin_attachment.md).
The estimate is distinct from a small canonical row bound for its mean.

## 1. Complete grouped matrix and the real domain

Use the actual starting depth \(b=3^j\), fixed grouping \(L=3^k\),
full history average \(Q_{\rm history}\), and twenty-four-path matrix
\(D_b^{\rm cov}\) of
[curved_grouped_fermion_mean.md](../../curved_grouped_fermion_mean.md).
The opposite curvature stabilizer cancels before this definition:
\[
\mathcal A
 =D_b^{\rm cov}(U_0)+\kappa_L Q_{\rm history}^{\dagger}
                                    Q_{\rm history}+mI,
\qquad \kappa_L=\frac2{L-1}.
\tag{1}
\]
All fine coordinates and all intermediate gauge variables remain.
An auxiliary regional separation below partitions coordinates; both
parts are integrated in the unchanged original functional.
The parameter \(m\) in (1) is an additive running reference mass.
As proved in
[complete_mass_chart.md](../../mass/complete_mass_chart.md), the
fully transported bare-mass family is not obtained by adding \(mI\)
to the zero-mass repeated family. That entire difference belongs
to the actual interaction if (1) is used as its reference.
The disk below is not, by itself, a transported bare-mass disk.

Keep the original
\(\sigma=(2^{21}\pi^2)^{-1}\) and the lattice sums \(S_0,S_1,S_2\).
The complete cover kernels satisfy
\[
\|D_b(r)\|\le4e^{-\sigma|r|_1},\qquad
\operatorname{Re}(D_b+\kappa_LQ_L^\dagger Q_L)
 \ge\frac4{27\pi^2L(L-1)}I .
\tag{2}
\]
The second statement is the full cell inequality in
[grouped_free_mean.md, Section 2](../../grouped_free_mean.md).
By zero extension it holds on every union of complete \(L\)-cells
on the infinite cover. It retains all aliases and spinor-color rows.

Choose the least positive integer \(R\) satisfying
\[
 R^2\ge
 \frac{27\pi^4L(L-1)}2 S_2(e^{-\sigma}).
\tag{3}
\]
Set the explicit local comparison budget
\[
 K=48LR\,S_1(e^{-\sigma})
             +\kappa_L(96L^2R+8L).
\tag{4}
\]
Choose a positive history threshold obeying
\[
 \varepsilon\le
 \min\left\{\frac1{24},
       \frac1{27\pi^2L(L-1)K}\right\}.
\tag{5}
\]
It may also obey every smaller threshold required by the cited smooth
mean theorem; imposing their minimum causes no conflict.

Mark every \(L\)-cell whose closed fine-cell box meets a first-level
plaquette violating \(\|I-U_{0,p}\|\le\varepsilon\), or meets the complete
fine-cover support of an interlevel comparison violating equation (4)
of the smooth mean theorem. Include endpoint cells on a cell boundary.
Call this full marked set the bad core. This definition includes every
level, actual straight interlevel path, and fundamental plaquette needed
by the following local comparison. It excludes no configuration.

Let \(D\) contain every \(L\)-cell at maximum-coordinate cell distance
at most \(4R+4\) from the bad core. Let \(G\) be its complement.
Denote by \(\mathcal A_G\) the principal matrix on all twelve coordinates
at every fine site in \(G\). Values on the bad core remain arbitrary.
When \(G\) is empty all following good integrals are interpreted as
the scalar one, and the entire original integral is a rough polynomial.

## 2. Local comparison on a good collar

Use the complete localization functions from
[curved_fermion_reference.md, Section 4](../../../stage35_followup_20261124/gauge/curved_fermion_reference.md),
now constant on each \(L\)-cell. Their supports have side at most \(2R\)
in cell units and \(2LR\) in fine units, and
\[
 \sum_z h_z(x)^2=1,\qquad
 \sum_z|h_z(x)-h_z(y)|^2
       \le\frac{\pi^2}{4R^2}|x-y|_1^2.
\tag{6}
\]
Every box with \(h_z\lambda_G\ne0\) lies inside the unmarked
neighborhood supplied by the collar. Every fundamental plaquette and
interlevel comparison used inside that box therefore satisfies the
original bound by \(\varepsilon\).

Gauge along the increasing-coordinate tree from a box corner.
Moving one edge through the three later coordinate segments uses at
most \(6LR\) plaquettes. A fundamental chord bounded by \(\varepsilon\)
has adjoint chord bounded by \(2\varepsilon\). Thus every based fine
edge in this box satisfies
\[
 \|\operatorname{Ad}U_e^{\rm local}-I\|
                      \le12LR\varepsilon .
\tag{7}
\]
Each of the twenty-four shortest coordinate-order paths between
two endpoints in the box stays in that same convex box. Summing
their complete kernels proves
\[
 \|D_b^{\rm cov}|_{\rm box}-D_b|_{\rm box}\|_{\rm row,col}
             \le48LR\varepsilon S_1(e^{-\sigma}).
\tag{8}
\]
The norm here is a complete spinor-color block row or column norm.

An entry of the actual history average unfolds to at most \(4(L-1)\)
fine edges. The exact interlevel telescoping estimate from the smooth
mean proof bounds its fundamental mismatch by \(2L\varepsilon\),
and its adjoint mismatch by \(4L\varepsilon\).
After (7), each complete transport in this average differs from the
free one by at most
\[
 48L^2R\varepsilon+4L\varepsilon .
\tag{9}
\]
The two transports in \(Q_{\rm history}^\dagger Q_{\rm history}\)
double this error. Its complete absolute block row and column sums
are one: there are \(L^4\) coefficients of weight \(L^{-4}\)
in each cell row. Consequently (8)--(9) give the total error
\(K\varepsilon\), including the actual history average.

The free compression (2), (5), and this exact comparison show
\[
 \operatorname{Re}\mathcal A_{G,\,m=0}|_{\rm box}
       \ge \frac3{27\pi^2L(L-1)}I .
\tag{10}
\]
The comparison uses the entire free compression with zero extension,
not a periodically closed box and not a restricted physical mode family.

## 3. Complete good gap, mass interval, and complex neighborhood

The exact localization error has kernel
\[
 -\frac12\mathcal A_{G,\,m=0}(x,y)
             \sum_z(h_z(x)-h_z(y))^2 .
\tag{11}
\]
The history-average part vanishes in (11), because its endpoints
belong to the same \(L\)-cell. The complete Dirac row and column
error is at most
\[
 \frac{\pi^2}{2R^2}S_2(e^{-\sigma})
                    \le\frac1{27\pi^2L(L-1)} .
\tag{12}
\]
Summing (10) proves
\[
 \boxed{\operatorname{Re}\mathcal A_{G,\,m=0}
              \ge\frac2{27\pi^2L(L-1)}I.}
\tag{13}
\]
This argument is first on the infinite cover. The bad set and its
complement are periodic sets there. The complete first-moment
cover-to-quotient argument used in the cited curved-reference proof
applies to their compressed matrix as well: the matrix has the same
uniform exponentially summable off-diagonal envelope. It yields
(13) on every compatible finite torus with the original thermal sign.
All winding terms and all holonomies are retained.

Allow the full complex mass disk
\[
 |m|\le\frac1{54\pi^2L(L-1)}.
\tag{14}
\]
Use independent relative Pauli coordinates about every real history
link. Reversed paths use holomorphic group inverses. A complete word
with \(w\) actual link factors has coefficient majorant \(e^{3\rho w}\).
The Dirac variation is at most
\(12\rho S_1(e^{-\sigma/2})\).
The pair of history transports has at most \(16L\) actual link
factors, so its variation is at most
\(\kappa_L(e^{48\rho L}-1)\le96\kappa_LL\rho\)
when \(\rho\le1/(192L)\).
Take
\[
 \rho=\min\left\{
 \frac{\sigma}{12},\frac1{192L},
 \frac1{54\pi^2L(L-1)
          [12S_1(e^{-\sigma/2})+96\kappa_LL]}
                         \right\}.
\tag{15}
\]
The mass cost (14) and complex variation cost (15) each use one
quarter of (13). Hence, uniformly over all real admitted good
neighborhoods and all arbitrary real compact fields outside them,
\[
 \boxed{\operatorname{Re}\mathcal A_G
       \ge cI,\quad
 c=\frac1{27\pi^2L(L-1)},\quad
 \|\mathcal A_G^{-1}\|\le27\pi^2L(L-1).}
\tag{16}
\]
This is an actual principal-compression estimate. In general,
invertibility of a complete matrix does not imply invertibility of
its principal submatrices; (13) is what supplies that missing step.

## 4. Coefficientwise compact envelopes with full background supports

The pointwise statement (16) alone is insufficient for a source
forest. Here is an explicit stronger construction at a fixed complete
cut geometry \(G,D\). The geometry is held fixed in every complex
derivative and every coefficient supremum below. Actual sharp bad-event
indicators are separate compact factors, not holomorphic variables in
this inverse theorem. It adapts
[finite_support_inverse_logarithm.md](../../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md)
with the individual endpoint suprema of
[global_compact_majorana_atoms.md, Section 2](../../../stage40_connected_20261124/extraction/global_compact_majorana_atoms.md).

Set
\[
 \beta=\min\{\sigma/4,1/(64L)\},\qquad
 H=4S_0(e^{-\sigma/2})+4.
\tag{17}
\]
Assign a Dirac atom its entire path length. Assign a history pair the
conservative length \(16L\), including the root attachments between
levels. Each support lies within that fine-cover distance of either
endpoint, is connected when these root attachments are included,
and has at most its declared length plus one vertices.
The complete length-weighted block row and column bound is \(H\):
the Dirac contribution is at most \(4S_0(e^{-\sigma/2})\);
the history contribution is at most
\(\kappa_L e^{48\rho L+16\beta L}<2\); and (14) costs less than one.
Deleting endpoint rows and columns cannot increase these atom bounds.

Use
\[
 \lambda=\frac{2H^2}{c},\qquad
 q=\sqrt{1-\frac{c^2}{4H^2}},\qquad
 B_\ell^{\rm sup}
 =\frac{(2\ell+1)^4}{\lambda}
       \frac{1+11q+11q^2+q^3}{(1-q)^5},\qquad
 t_\ell=eH e^{-\beta\ell/2}.
\tag{18}
\]
Choose the least integer \(\ell\ge16L\) with
\[
 He^{-\beta\ell}\le c/2,\qquad
 t_\ell B_\ell^{\rm sup}\le1/32.
\tag{19}
\]
Then choose the least positive integer \(N\) with
\[
 (2N\ell+1)^4 q^N\le1/32,\qquad
 V_N=(k+1)(4N\ell+3)^4.
\tag{20}
\]
The factor \(k+1\) counts every actual history level in a fixed
fine-cover box. There are at most \(12V_N\) Pauli coordinates.
Periodic coincidences decrease these counts; no independent link
or source is dropped. Choose
\[
 s\le\frac{\rho}{48V_N},\qquad
 128a\le\min\{1,\beta/4,\log(4/3)/V_N\}.
\tag{21}
\]
All choices are finite, positive, and depend only on the fixed grouping.

For clarity, the following is the complete exact construction.
Keep all atoms of length at most \(\ell\) in \(\mathcal A_{G,\ell}\)
and denote the entire remaining sum by \(R_\ell\). Form
\[
 S=I-\mathcal A_{G,\ell}/\lambda,\quad
 T=\lambda^{-1}\sum_{n=0}^{N-1}S^n,\quad
 E=-S^N+R_\ell T.
\tag{22}
\]
This temporary finite polynomial does not change the physical
matrix: the exact identity is
\[
 \boxed{\mathcal A_G^{-1}
          =T\sum_{n=0}^{\infty}(-E)^n.}
\tag{23}
\]
The complete block of \(S^n\) is bounded by \(q^n\) throughout the
common complex polydisc. It has at most \((2n\ell+1)^4\) endpoints
in a row. Bound each block coefficient by Cauchy's formula before
summing its compact supremum. The coefficient sum costs
\((1-s/\rho)^{-12V_N}<2\); the support weight costs at most \(4/3\).
The identity
\[
 \sum_{n\ge0}(n+1)^4q^n
       =\frac{1+11q+11q^2+q^3}{(1-q)^5}
\tag{24}
\]
then gives row bounds \(8B_\ell^{\rm sup}/3\) for \(T\) and \(1/12\)
for \(S^N\), with rooted bounds multiplied by \(V_N\).
This order of operations is essential: the compact supremum precedes
the endpoint and Taylor-coefficient sums.

For the long words use the explicit rooted budget
\[
 J_\ell=16e(k+1)H e^{-\beta\ell/4}
 \frac{1+11e^{-\beta/4}+11e^{-\beta/2}+e^{-3\beta/4}}
             {(1-e^{-\beta/4})^5}.
\tag{25}
\]
It follows by counting at most \((k+1)(2w+1)^4\) initial endpoints
for a word of length \(w\) containing a specified background root.
Thus \(\operatorname{row}(E)\le1/6\) and
\[
 \operatorname{root}(E)\le
 \frac{V_N}{12}
       +(J_\ell+t_\ell V_N)\frac83 B_\ell^{\rm sup}.
\tag{26}
\]
Multiplying complete blocks before passing to canonical scalar
entries costs at most \(144\). With all compact suprema taken
coefficientwise, the actual inverse has the bounds
\[
\begin{split}
 \Lambda_{\rm row}
 &=144\,\frac65\,\frac83 B_\ell^{\rm sup},\\
 \Lambda_{\rm root}
 &=144\left[
       \frac65 V_N\frac83 B_\ell^{\rm sup}
       +\frac{36}{25}\frac83 B_\ell^{\rm sup}
        \left\{\frac{V_N}{12}
          +(J_\ell+t_\ell V_N)\frac83 B_\ell^{\rm sup}\right\}
       \right].
\end{split}
\tag{27}
\]
Every support in (23) is the connected union of its complete fixed
boxes and long words. A matrix polynomial also reads the fixed
membership labels of \(G\) in those boxes. These are formal frozen
labels in (27), not an assertion that the original bad-event
footprints fit in the same boxes: deciding membership in \(G\)
reads the whole \((4R+4)\)-cell collar. In the physical compact
assembly those original indicator factors and their full footprints
must be adjoined separately to the joined component. No joint
holomorphic norm of the sharp indicators is claimed. The constants
in (27) are uniform in the fixed cut geometry, but coefficients
for distinct geometries are not equated.
No physical coarse or rough Pfaffian has been inverted.

## 5. Precise use and limitation

Equations (16), (23), and (27) provide the actual good covariance and
its complete coefficient envelopes at each fixed cut geometry for the
full mixed Berezin identity. They are uniform in starting free depth
and finite volume. Joining all actual cut-indicator footprints with
those covariance supports is a further compact assembly requirement.
They do not make the good-region mean a contraction near a rough
boundary; they do not imply a bound on a signed physical normalizer.
The rough polynomial, its original scalar coefficient, all contacts,
and all higher-degree interactions must remain as in the companion
note. The physical probability of the full multilevel bad core and
the next-input interaction test remain separate estimates.
