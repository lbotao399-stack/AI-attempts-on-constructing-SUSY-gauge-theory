# The complete grouped fermion mean on intrinsically small-curvature histories

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Task: Issue 72. Input: a573a6a4aab8412655530317e6e4fae2dac7e617.
Independent AI review is required.

This theorem keeps the actual gauge field at every intermediate level
of a fixed group of blocks. It does not replace their composed fermion
map by a forest evaluated on the first gauge field. Its conclusion is
a complete conditional fermion estimate on the stated history domain.
It does not estimate the probability of that domain, the complete scalar
output, or the interacting mass trajectory.

The construction uses an approximate inverse only as an algebraic
device: its exact error is inverted by a convergent full series. Every
spinor, color, site, alias, winding and source coefficient remains.

## 1. Actual history and exact grouped Gaussian

Let the starting free family have depth \(b=3^j\). Group \(k\) consecutive
original normalized blocks and put \(L=3^k\), where \(k\ge64\).
The gauge fields at these levels are \(U_0,\ldots,U_k\), in the actual
common root-color frames of the normalized kernels. The coisometry is
the complete product
\[
Q_{\rm history}
 =Q_3(U_{k-1})\cdots Q_3(U_0).
\tag{1}
\]
Every fine site occurs with coefficient \(L^{-2}\) and its actual
ordered history transport. The composed contact is
\((1-L^{-1})C^{-1}/2\), because every factor in (1) preserves the full
charge form and is a coisometry.

The full covariant starting matrix is exactly the twenty-four-path
extension in
[curved_fermion_reference.md](../stage35_followup_20261124/gauge/curved_fermion_reference.md).
Its opposite curvature stabilizer is canceled algebraically before the
following conditional matrix is formed. Write
\[
\begin{split}
\mathcal A
 &=D_b^{\rm cov}(U_0)+\frac2{L-1}
                 Q_{\rm history}^{\dagger}Q_{\rm history},\\
\mathcal M
 &=\frac{2\sqrt L}{L-1}\mathcal A^{-1}Q_{\rm history}^{\dagger}.
\end{split}
\tag{2}
\]
The complete conditional covariance is \(\mathcal A^{-1}C^{-1}\).
All remaining interactions stay inside the corresponding full Gaussian
expectation. The exact prefactor and original-source contact polynomial
are those of [grouped_free_mean.md](grouped_free_mean.md), with the
actual matrices (1)--(2). No physical massless inverse is used.

Assume the following fundamental-representation inequalities. Every
plaquette of the first field obeys
\[
\|I-U_{0,p}\|_{\rm op}\le\varepsilon.
\tag{3}
\]
For every oriented edge of every intermediate coarse lattice, its
coarse link differs from the straight three-link path in the preceding
field by at most \(\varepsilon\):
\[
\left\|U_{t+1}(x,\mu)
 -U_t(3x,\mu)U_t(3x+\widehat\mu,\mu)
                     U_t(3x+2\widehat\mu,\mu)\right\|_{\rm op}
\le\varepsilon,\qquad 0\le t<k.
\tag{4}
\]
The straight path is an actual member of the original eighty-one-path
gauge kernel. Its use in defining a domain removes none of the other
paths from that kernel or from the action. All complementary histories
must remain in the separate compact integral.

The theorem allows arbitrary global holonomies. Conditions (3)--(4)
do not assert that a single global gauge makes all links close to the
identity. All paths below are on the periodic integer cover, with the
original thermal spin signs.

## 2. Explicit free inverse and path moments

Use the exact lattice sums \(S_0,S_1,S_2\) and
\(\sigma=(2^{21}\pi^2)^{-1}\) from the cited curved-reference proof.
They sum \(1,|r|_1,|r|_1^2\), respectively, over all \(r\in\mathbb Z^4\)
with weight equal to their argument raised to \(|r|_1\).

The full real free inverse is bounded by \(327L\), as proved with all
alias blocks in
[grouped_covariance_and_original_sources.md](sources/grouped_covariance_and_original_sources.md).
Set
\[
\begin{split}
B_L&=327L,\qquad \kappa_L=\frac2{L-1},\\
s_L&=\min\left\{\frac{\sigma}{2},
\frac1{32B_L[S_1(e^{-\sigma/2})+4S_0(e^{-\sigma/2})]}\right\},\\
a_L&=\frac{s_L}{2^{16}L}.
\end{split}
\tag{5}
\]
These constants are independent of \(b\), the volume and the field.

The free matrix in an \(L\)-cell Bloch fiber is periodic in its coarse
momentum. For a complex imaginary increment \(v\), with
\(|v|_\infty\le\sigma/2\), its change has both block row and column sums
at most
\[
8|v|_\infty
 [S_1(e^{-\sigma/2})+4S_0(e^{-\sigma/2})].
\tag{6}
\]
Indeed a displacement \(r=Ln+s-r'\), with the two internal cell
positions \(s,r'\), has
\(|n|_1\le |r|_1/L+4\).
Use \(|e^{-v\cdot n}-1|\le |v|_\infty|n|_1
 e^{|v|_\infty|n|_1}\), the complete kernel bound
\(4e^{-\sigma|r|_1}\), and \(e^{4|v|_\infty}<2\).
The within-cell term \(\kappa_L Q_L^\dagger Q_L\) does not depend on
the coarse momentum. Schur's inequality gives the same operator bound.
Equations (5)--(6) bound the inverse perturbation by one quarter, so
the full complex free inverse has norm at most \(2B_L\).

Fourier contour shifts in all four coarse momenta consequently bound
each complete spinor block of its cover kernel by
\[
2B_L e^{-s_L|n|_1}.
\tag{7}
\]
This argument uses the full cell matrix and remains valid at all
physical zero momenta. It does not take a residue or omit an alias.

For \(q=0,1,2\), introduce the following explicit upper bounds on
weighted path moments:
\[
\begin{split}
A_q={}&4S_q(e^{-\sigma/2})
               +2\kappa_L(4L)^q,\\
R_0={}&4B_LL^4S_0(e^{-s_L/2}),\\
R_1={}&4B_LL^5[S_1(e^{-s_L/2})+4S_0(e^{-s_L/2})],\\
R_2={}&4B_LL^6[S_2(e^{-s_L/2})+8S_1(e^{-s_L/2})
                                      +16S_0(e^{-s_L/2})],\\
M_0={}&\frac43\,2^{23}L^{-3/2}S_0(e^{-\sigma/2}),\\
M_1={}&\frac43\,2^{23}L^{-1/2}
                       [S_1(e^{-\sigma/2})+4S_0(e^{-\sigma/2})],\\
M_2={}&\frac43\,2^{23}L^{1/2}
 [S_2(e^{-\sigma/2})+8S_1(e^{-\sigma/2})+16S_0(e^{-\sigma/2})].
\end{split}
\tag{8}
\]
Here \(S_q\) in the first line is precisely one of the three already
defined lattice sums. The bounds \(A_q,R_q\) hold for both row and column
sums. Only the fine-row sum is asserted for the rectangular mean \(M_q\).

To verify (8), the inverse kernel (7) has \(L^4\) possible internal
column sites. A path to its endpoint has length at most
\(L(|n|_1+4)\). The free mean has no internal column multiplicity and
its corresponding coefficient is at most
\(2^{23}L^{-3/2}e^{-\sigma|n|_1}\), by the complete free calculation.
The factor \(4/3\) pays the endpoint and internal-cell exponential
weights. A weight up to \(e^{s_L\ell/(256L)}\) on a path of length
\(\ell\) is already included in every line of (8).

The free canonical scalar-entry mean row bound therefore obeys
\[
12M_0<\frac1{32}\qquad (L\ge3^{64}).
\tag{9}
\]
This follows from the strict bound \(3/128\) in the free proof,
multiplied by \(4/3\). The factor twelve is a safe conversion from a
complete spinor-color block norm to a scalar row sum. It selects no
spinor or color coordinates.

## 3. Complete covariant coefficients and their exact multiplication error

For each free cover matrix entry use the increasing-coordinate path
between its endpoints and multiply its full spinor coefficient by the
adjoint transport on that path in \(U_0\). This defines the covariant
images of the full free matrix, inverse and mean. These are auxiliary
matrices used to compute an exact error, not replacements for (2).

Assign every coefficient its full connected path support, including
its endpoints. The norm used in this proof sums block-operator
coefficient norms in a row or column, weighted by
\[
e^{a_L|Y|+a_L\,{\rm dist}_{\rm fine}(x,y)}.
\tag{10}
\]
Here \(Y\) is the complete set of fine and intermediate sites in the
coefficient. Each level-\(t\) edge is counted with its fine-cover
length \(3^t\). Complex relative Pauli coordinates at every actual
link have coefficient radius
\[
0<\rho\le\min\{a_L,\varepsilon/12\}.
\tag{11}
\]
The norm includes the full absolute Taylor coefficient series at this
radius. Products use the union of supports and the triangle inequality
for distance, hence this matrix norm is submultiplicative.

A complete adjoint word of length \(\ell\) has Taylor coefficient
majorant at most \(e^{3\rho\ell}\). A plaquette chord, or the closed
interlevel chord in (4), has majorant at most
\[
2\varepsilon+e^{12\rho}-1
\le2\varepsilon+24\rho\le4\varepsilon.
\tag{12}
\]
Use \(\rho<1/24\), which already follows from (5) and (11).

Two concatenated coordinate paths and the direct coordinate path
between their outer endpoints form a word of zero displacement on the
cover. If the first two lengths are \(\ell_1,\ell_2\), the closed
word has length at most \(2(\ell_1+\ell_2)\). Reordering neighboring
steps fills it with at most \(2(\ell_1+\ell_2)^2\) plaquettes.
The exact telescoping formula in
[three_curvature_word_remainder.md](compact/three_curvature_word_remainder.md),
equation (12), keeps every complete suffix. A coefficient word and its
marked plaquette can be assigned support of length at most
\(32(\ell_1+\ell_2)\). There is no exponential of the filling area.

Equations (10)--(12) and this length bound are paid by the path weight
already reserved in (8): \(161a_L\le s_L/(256L)\).
Allowing a further factor two, the exact multiplication error for
two such covariant kernels is bounded by
\[
16\varepsilon\,
  [K_2H_0+2K_1H_1+K_0H_2],
\tag{13}
\]
when their complete weighted path moments are \(K_q,H_q\).
It is a convergent sum of actual curvature chords with all their
connected coefficient supports. The scalar free convolution is
performed before claiming that its zero entries cancel.

All cancellations in this argument have zero displacement on the
cover. On a finite torus the sums are periodized with the exact
thermal signs. Nonzero winding paths remain in each matrix; no
noncontractible holonomy is filled by a plaquette argument.

## 4. The actual multilevel forest error

Unfold a level-\(t\) straight edge into \(3^t\) first-level edges.
If its fundamental discrepancy is bounded by \(e_t\), the complete
telescoping identity gives
\[
e_0=0,\qquad e_{t+1}\le\varepsilon+3e_t,\qquad
e_t\le\frac{3^t-1}{2}\varepsilon.
\tag{14}
\]
This is a bound on the exact ordered product, without commuting any
links. An original cell forest path uses at most eight edges.
All \(k\) paths in one entry of \(Q_{\rm history}\) consequently
unfold to a fine path of length at most \(4(L-1)\).
Their total fundamental discrepancy is at most \(2L\varepsilon\).
The adjoint discrepancy is at most twice that amount.

For a pair of history paths in
\(Q_{\rm history}^\dagger Q_{\rm history}\), the unfolded path has
length at most \(8L\). With the direct coordinate path it makes a
closed word of length at most \(12L\), filled by at most \(72L^2\)
plaquettes. Equation (12), the mixed-edge substitutions (14), and
the retained coefficient words give the following conservative
complete bounds:
\[
\begin{split}
\|Q_{\rm history}^\dagger
       -{\rm cov}(Q_L^\dagger)\|_{\rm row}
  &\le1024\varepsilon,\\
\|Q_{\rm history}^\dagger Q_{\rm history}
       -{\rm cov}(Q_L^\dagger Q_L)\|_{\rm row,col}
  &\le2048L^2\varepsilon.
\end{split}
\tag{15}
\]
For the first line the transport bound is at most \(1024L^2\varepsilon\)
and the exact entry weight is \(L^{-2}\). For the second line there
are \(L^4\) entries of weight \(L^{-4}\) in each complete cell row
or column. The constants in (15) include the same factor-two
support/Taylor margin as (13). No product of coisometries is replaced
by its first-level value.

The twenty-four-path average in \(D_b^{\rm cov}\) differs from its
coordinate-path image by exactly the same filled-loop calculation.
Its complete row/column error is at most
\(64\varepsilon S_2(e^{-\sigma/2})\). Thus, with
\[
E_A=64S_2(e^{-\sigma/2})+2048\kappa_LL^2,
\tag{16}
\]
the difference between \(\mathcal A\) and the covariant image of its
full free counterpart has norm at most \(E_A\varepsilon\).

## 5. Invert the complete error and retain the small mean

Define only explicit numerical bounds,
\[
\begin{split}
E_R={}&E_AR_0+
       16[A_2R_0+2A_1R_1+A_0R_2],\\
E_M={}&E_AM_0+
       16[A_2M_0+2A_1M_1+A_0M_2]
                       +1024\kappa_L\sqrt L.
\end{split}
\tag{17}
\]
Choose the real history threshold
\[
0<\varepsilon\le
\min\left\{\frac1{24},\frac1{4E_R},
                   \frac1{1536R_0E_M}\right\}.
\tag{18}
\]
All quantities in (18) are explicitly finite and positive for the
fixed \(L\). They do not depend on the starting depth or volume.

Multiply \(\mathcal A\) by the covariant image of the full free inverse.
Its product is the identity plus an exact error of norm at most
\(\varepsilon E_R\le1/4\), by (13) and (16).
Inverting this error by the complete Neumann series proves
\[
\boxed{\quad
\|\mathcal A^{-1}\|_{\rm row,col}\le2R_0.
\quad}
\tag{19}
\]
On a finite torus a right inverse is the full inverse. On the cover,
the reverse multiplication has the same bound and gives a left
inverse as well. Every Neumann term has its complete connected
background support, and their norm sum converges geometrically.
The statement includes holomorphic coefficient locality at (11).

The exact free identity
\(\mathcal A_{\rm free}\mathcal M_{\rm free}
 =\kappa_L\sqrt L Q_L^\dagger\)
and the same multiplication calculation give
\[
\|\mathcal A\,{\rm cov}(\mathcal M_{\rm free})
 -\kappa_L\sqrt L Q_{\rm history}^\dagger\|_{\rm row}
\le\varepsilon E_M.
\tag{20}
\]
Subtracting this exact residual after multiplication by the full
inverse (19) yields the actual mean (2). Conversion to the complete
canonical scalar-entry row norm costs at most twelve. Hence
\[
\begin{split}
\|\mathcal M\|_{\rm canonical\ row}
&\le12M_0+24R_0E_M\varepsilon\\
&<\frac1{32}+\frac1{64}
 =\frac3{64}<\frac1{16}.
\end{split}
\tag{21}
\]
The row estimate is not an operator-norm contraction. The full mean
operator has the different physical scaling described by the cited
linear-growth source theorem.

## 6. One fixed fermion radius for the complete conditional Gaussian

For a real history in (3)--(4), the covariance in (19) has Gram
factor bound \(\sqrt{2R_0}\). Use the same input and output canonical
fermion radius
\[
h=1+2\sqrt{2R_0}.
\tag{22}
\]
The complete mean substitution costs at most \(h/16\).
If original left-source rows at this step have
\(\sum_i\rho_i\|F_i\|_2\le1/(4R_0)\), their full Gaussian translation
costs at most \(1/2\), because its matrix is exactly
\(-\mathcal A^{-1}C^{-1}F^T\).
The mean, covariance and all such source translations therefore fit
strictly within the same radius:
\[
\frac h{16}+\sqrt{2R_0}+\frac12=\frac9{16}h<h.
\tag{23}
\]
The full original-source quadratic exponential, the conditional
Pfaffian and the scalar block normalization remain. The conclusion
is an all-degree substitution estimate, not a truncation of the
interaction or of its source polynomial.

## 7. Exact scope for the physical step

This calculation repairs the fixed-radius fermion-mean loss on a
specified intrinsic full-history domain. It also supplies genuine
finite connected coefficient supports for its inverse and mean,
with constants independent of the starting free depth and volume.
The additional Taylor radius and spatial exponent are very small
but fixed once \(L\) is fixed.

To close C15 one must still prove that the complete interacting
output, including its scalar compensation, all extracted couplings,
every higher fermion term and the rough-history activities, belongs
to the next input domain. The probability and source-weighted cost
of the complement of (3)--(4) are not proved by (19)--(23).
The output-to-input rooted interaction map also requires its
actual support sums and the complete relevant-coefficient tests.

To close C14 or B08 one additionally needs the actual physical
source/composite dictionary, signed normalization and tuned mass
trajectory. A covariance estimate at zero reference mass does not
establish any of those assertions. No milestone credit is claimed
for this conditional Gaussian theorem.
