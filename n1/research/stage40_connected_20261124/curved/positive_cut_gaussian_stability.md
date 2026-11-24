# Positive cut ratios under every Gaussian forest interpolation

**24 November 2026. Author: GPT-6 Astra Pro, root agent.**
**Human operator: Li Botao.**

This lemma controls the unbounded quadratic density factors that arise
when an actual compact rough region is compared with one common Gaussian.
It uses precisely the positive vacuum Hessian summands supplied by
[shifted_compact_coercivity.md](shifted_compact_coercivity.md).
It does not replace a compact rough integral by a Gaussian integral.
The compact variables belong to the exact rough insertion; the Gaussian
variables inside a removed region are auxiliary integration variables.

## 1. Positive matrices on the full coordinate space

Let \(H\) be a complete real vacuum Hessian and let \(V_i\) be sums of
its positive local Hessian summands removed around distinct designated
rough regions. Suppose their collar supports \(J_i\) are pairwise
disjoint. Touching collars are grouped before this statement is used.
Thus each \(V_i\) is supported in the complete coordinate block \(J_i\).
Write

\[
 V=\sum_i V_i,\qquad C=H^{-1}.
 \tag{1}
\]

Assume the actual full and cut bounds

\[
 0\le V,\qquad H-V\ge c\mathbf1,\qquad H\le M\mathbf1,
 \qquad 0<c\le M.
 \tag{2}
\]

The same assumptions hold for every subset of the disjoint collars.
For the curved first Wilson step the checked sufficient values are

\[
 c=\frac1{6816},\qquad M=25,\qquad
 \kappa=\frac cM=\frac1{170400}.
 \tag{3}
\]

The diagonal block in a removed region is the on-site Hessian; no
zero eigenvalue is introduced. All 732 real gauge coordinates of each
cell remain in the matrices.

Conjugating the second inequality in (2) by \(C^{1/2}\) gives

\[
 C^{1/2}VC^{1/2}
 \le\mathbf1-cC\le(1-\kappa)\mathbf1.
 \tag{4}
\]

The positive matrices \(C^{1/2}VC^{1/2}\) and \(V^{1/2}CV^{1/2}\)
have the same nonzero eigenvalues: they are the two products of a
matrix and its transpose. Hence

\[
 0\le V^{1/2}CV^{1/2}\le(1-\kappa)\mathbf1.
 \tag{5}
\]

## 2. The exact interpolation and its retained gap

Partition all active coordinates into the collar blocks and any
additional disjoint blocks. Let \(T\) be any real positive semidefinite
matrix on these blocks with diagonal entries one. A forest matrix is
one such choice: its off-diagonal entry is the minimum interpolation
parameter along the unique forest path, and is zero between different
components. Its positivity follows by expressing it as an integral of
the matrices of the partitions obtained by removing edges below a given
parameter.

Multiply every covariance block \(C_{ij}\) by \(T_{ij}\); denote the
result by \(C_T\). This block multiplication preserves positivity and
the identity matrix. For example, if
\(T_{ij}=\sum_\ell v_{\ell i}v_{\ell j}\), it is the sum of the
positive congruences by the block-diagonal matrices
\(\operatorname{diag}(v_{\ell i}\mathbf1_i)\).
It follows that

\[
 \frac1M\mathbf1\le C_T\le\frac1c\mathbf1.
 \tag{6}
\]

The square root \(V^{1/2}\) is block diagonal on the same partition.
It therefore commutes with this block multiplication in the exact
following sense:

\[
 V^{1/2}C_TV^{1/2}
   =\bigl(V^{1/2}CV^{1/2}\bigr)_T
   \le(1-\kappa)\mathbf1.
 \tag{7}
\]

This step requires disjoint collar blocks. An arbitrary assignment of
overlapping positive terms to separate forest vertices would not satisfy
it. Grouping their connected overlap components preserves positivity,
their actual union of supports, and the bound (2).

For any \(p>1\) satisfying \(p(1-\kappa)<1\), put
\(\delta=1-p(1-\kappa)>0\). The complete Gaussian moment is exactly

\[
\begin{aligned}
 \mathbb E_{C_T}\exp\!\left(\frac p2\phi^TV\phi\right)
 &=\det\bigl(\mathbf1-p C_T^{1/2}VC_T^{1/2}\bigr)^{-1/2}\\
 &\le\delta^{-\operatorname{rank}V/2}.
\end{aligned}
\tag{8}
\]

All determinants have positive real arguments. Every unit eigenvalue
outside the rank of \(V\) cancels exactly. In particular (8) pays no
factor for the exterior volume. The associated tilted Gaussian remains
positive since

\[
 C_T^{-1}-pV
 \ge\delta C_T^{-1}\ge c\delta\mathbf1.
 \tag{9}
\]

One exact sufficient choice for (3) is

\[
 q=340800,\qquad
 p=\frac{340800}{340799},\qquad
 \delta=\frac1{340799},\qquad
 \frac1p+\frac1q=1.
 \tag{10}
\]

Indeed \(p(1-\kappa)=340798/340799\). Since
\(\operatorname{rank}V\le732|\bigcup_i J_i|\), (8) has the explicit
collar cost

\[
 340799^{366|\bigcup_i J_i|}.
 \tag{11}
\]

## 3. Complete coefficient-valued rough insertions

Use a submultiplicative norm on the complete even Taylor and exterior
coefficient algebra. Suppose an insertion on block \(J_i\), with all
its original sources present, satisfies the pointwise bound

\[
 \|F_i(\phi_{J_i})\|
 \le b_i\exp\!\left(\frac12\phi_{J_i}^TV_i\phi_{J_i}\right).
 \tag{12}
\]

The number \(b_i\) must be supplied by the actual integrated compact
rough density and its unchanged normalization. It is not assumed small
in this lemma. It may include the complete finite collar cost from
the Majorana source insertion. Multiplication, (8), and the same
positive Gaussian measure give

\[
 \left(\mathbb E_{C_T}\prod_i\|F_i\|^p\right)^{1/p}
 \le \left(\prod_i b_i\right)
       \delta^{-\operatorname{rank}V/(2p)}.
 \tag{13}
\]

The coefficient algebra contributes no extra dimension factor. If a
factor's actual dependence extends outside its collar, its declared
block must include that dependence, or the factor must first be expanded
into its complete support-labelled atoms. Equation (13) does not declare
such a dependence to be local.

## 4. Gaussian smoothing without differentiating hard boundaries

The following derivative estimate records how (13) can be used in a
forest calculation. Set \(c_0=1/(2M)\). Split the Gaussian covariance as

\[
 C=c_0\mathbf1+(C-c_0\mathbf1).
 \tag{14}
\]

Integrate the independent Gaussian of covariance \(c_0\mathbf1\) in
each disjoint block, and denote the resulting function by
\(\widetilde F_i(\psi)=\mathbb E_\xi F_i(\psi+\xi)\).
Here all scalar coordinates of \(\xi\) are independent, and different
blocks use independent variables. Hard indicators and compact-density
boundaries in \(F_i\) are retained inside this integral.

For a multi-index \(\nu\) of total order \(d\), differentiation of the
Gaussian density, rather than the insertion, yields

\[
 \partial^\nu\widetilde F_i(\psi)
 =c_0^{-d/2}\mathbb E_\xi\!
   \left[H_\nu(\xi/\sqrt{c_0})F_i(\psi+\xi)\right].
 \tag{15}
\]

The polynomial \(H_\nu\) is fixed by the generating identity

\[
 \exp(z\cdot x-z\cdot z/2)
   =\sum_\nu H_\nu(x)\frac{z^\nu}{\nu!}.
 \tag{16}
\]

No regularity of the original hard indicator is needed. Its exponential
growth bound in (12) is integrable in the local convolution because
\(c_0\|V_i\|\le1/2\). Differentiation under that Gaussian integral is
then justified by a polynomial times an integrable Gaussian majorant.

For completeness, a sufficient all-order polynomial bound follows
directly from (16), without importing a moment theorem. The \(L^q\)
norm of its left side on a complex polytorus of radii \(r_j\) is at
most
\(\exp[(q+1)\sum_j r_j^2/2]\).
Cauchy's formula and Minkowski's inequality, with
\(r_j^2=\nu_j/(q+1)\) for \(\nu_j>0\), therefore give

\[
\begin{aligned}
 \|H_\nu\|_{L^q}
 &\le \nu!\prod_{\nu_j>0}
       \left(\frac{e(q+1)}{\nu_j}\right)^{\nu_j/2}\\
 &\le [e(q+1)]^{d/2}\sqrt{\nu!}
 \le [e(q+1)]^{d/2}\sqrt{d!}.
\end{aligned}
\tag{17}
\]

The middle inequality uses
\(\nu_j!\le\nu_j^{\nu_j}\) separately for each positive integer
\(\nu_j\). The order-zero value is one.

Use the interpolated covariance
\((C-c_0\mathbf1)_T\) for \(\psi\). Then \(\phi=\psi+\xi\)
has exactly covariance \(C_T\).
For any assigned derivative multi-indices \(\nu_i\), with total
order \(N=\sum_i|\nu_i|\), the triangle inequality in (15), Hölder's
inequality with the exact exponents in (10), independence of the
separate \(\xi\) blocks, (13), and (17) prove

\[
\begin{aligned}
 \mathbb E_\psi\prod_i
       \|\partial^{\nu_i}\widetilde F_i(\psi)\|
 \le{}&
 \left(\frac{e(q+1)}{c_0}\right)^{N/2}
 \prod_i\sqrt{\nu_i!}\,
 \left(\prod_i b_i\right)
 \delta^{-\operatorname{rank}V/(2p)}.
\end{aligned}
\tag{18}
\]

Here \(\nu_i!=\prod_j\nu_{i,j}!\) is the product over the actual scalar
coordinates of the activity. It is essential to retain this product
when summing child attachments at each coordinate. The weaker replacement
\(\sqrt{\nu_i!}\le\sqrt{|\nu_i|!}\) is allowed for a specified tree but
need not be made in an all-order support summation.

Every expectation and its positive scalar normalizer in this estimate
is specified. In particular the Hölder exponent on the insertions is
close to one. Replacing it by two would in general invalidate the
positive cut stability.

For a tree with \(n\) vertices, \(N=2(n-1)\). With (3), (10), and
\(c_0=1/50\), the derivative cost in (18) is exactly bounded by

\[
 (17040050e)^{n-1}\prod_i\sqrt{\deg(i)!}.
 \tag{19}
\]

The original cross-covariance entries and all their spatial sums still
multiply (18). The tree identity used for such an application is
Theorem 1 of Abdesselam,
[Notes on the Brydges--Kennedy--Abdesselam--Rivasseau forest interpolation
formula](https://mabdesselam.github.io/BKAR.pdf); its partition-polytope
positivity agrees with Section 2. This note proves the additional
positive-cut stability and derivative majorants needed for the
unbounded insertions.

## 5. Precisely what still has to be assembled

Equations (8), (13), and (18) are uniform, all-order estimates for
specified disjoint support blocks. They remove an otherwise invalid
use of an exterior-volume supremum or a squared rough insertion.
They do not by themselves sum arbitrary overlap polymers. That sum
must retain their support sizes, every cross-covariance contraction,
and the actual small factors \(b_i\).

The exact compact-to-Gaussian activity identity and the complete
support-labelled Majorana function decomposition must be supplied
before this lemma is applied to the physical blocking integral.
The common scalar normalization, the central source polynomial, and
all compact integrations must survive that assembly. No new milestone
completion is claimed by this matrix and integration lemma alone.
