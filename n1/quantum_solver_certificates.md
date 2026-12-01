# Certifying an approximate gluino solve through physical zero modes

This note turns a **full column residual** of the existing gapped fine
operator into an error bound for actual, normalized gluino source
integrals. It applies at the original nonconstant compact gauge cutoff.
It does not assume an inverse bound for the physical massless Dirac
operator. The same finite matrices used to treat zero-mode saturation
also make numerical approximation stable through kernels.

The inputs are those of [fermion refinement](fermion_refinement.md) and
[the finite-source formula](gluino_source_mass_endpoint.md). Keep the
original Haar law, fundamental admissibility, Majorana orientation and
heat subtraction. No physical field or action is rescaled. Matrix scales
introduced below occur only in inequalities.

## 1. Which inverse is approximated

Use the existing notation
$$
L=\not D_f+2B^\dagger B,\qquad G=L^{-1},\qquad
D_{\rm in}=2-4BGB^\dagger .
$$
There are $V=N^4$ sites, hence $12V$ complex site spin-color components.
The covariant average obeys $\|B\|\le1$ and the charge matrices $C$ are
unitary on their respective fine and site spaces. The admissible
gapped-block theorem supplies a volume-independent bound
$$
\|G\|\le M,\qquad M\ge1 .
$$
Increasing a known bound to one is harmless. The physical operator
$\not D_f$ may have a kernel of any allowed dimension. In particular the
bound on $G$ is not a physical gluino mass gap.

For $2k$ ordered fine gluino sources, let $F$ be their row map, exactly as
in the linked finite-source formula. Its norm is the positive Hilbert
operator norm. Let $X_B,X_F$ be computed approximations to
$GB^\dagger$ and $GC^{-1}F^T$. Suppose that their **entire fine residuals**
satisfy
$$
\|B^\dagger-LX_B\|\le\eta,\qquad
\|C^{-1}F^T-LX_F\|\le\eta.                         \tag{1.1}
$$
These columns must lie in the domain of $L$. Multiplication by its
actual inverse gives the identities and bounds
$$
\begin{aligned}
GB^\dagger-X_B&=G(B^\dagger-LX_B),
&\|GB^\dagger-X_B\|&\le M\eta,\\
GC^{-1}F^T-X_F&=G(C^{-1}F^T-LX_F),
&\|GC^{-1}F^T-X_F\|&\le M\eta .
\end{aligned}                                                   \tag{1.2}
$$
In a Fourier implementation (1.1) includes the omitted modes of both
the smooth source and the residual. A projected residual alone is
insufficient. The replay includes a zero projected residual with full
residual norm one.

The exact bordered source matrix is
$$
\begin{pmatrix}
C D_{\rm in}&2CBGC^{-1}F^T\\
-2FGB^\dagger&FGC^{-1}F^T
\end{pmatrix}.                                                  \tag{1.3}
$$
Its Pfaffian divided by $\operatorname{Pf}(2C)$, multiplied by the
original gapped heat weight $\mathcal W(L)$, is the unnormalized
fermion insertion. This holds on physical kernel strata as well as on
invertible fields. It uses only the gapped inverse $G$.

Replace the two exact column families in (1.3) by $X_B,X_F$.
Antisymmetrize the resulting matrix with $(K-K^T)/2$ before computing its
Pfaffian. Here $K$ denotes that temporary numerical matrix. Since the
exact matrix is skew and transpose preserves the spectral norm,
antisymmetrization cannot enlarge its norm error.

## 2. A Pfaffian error bound with no inverse of the matrix

For complex skew matrices of size $2n$, the following finite-dimensional
inequality holds:
$$
\boxed{
\|K\|\le R,\quad\|\widetilde K-K\|\le e
\quad\Longrightarrow\quad
|\operatorname{Pf}\widetilde K-\operatorname{Pf}K|
\le n(R+e)^{n-1}e .}                              \tag{2.1}
$$
There is no lower singular-value hypothesis.

Here is a proof, including the needed matrix reduction. If
$Kv=\sigma u$ and $K^\dagger u=\sigma v$ for unit singular vectors and
$\sigma>0$, then $K^T=-K$ gives
$$
K\bar u=-\sigma\bar v,\qquad
v^\dagger\bar u=\overline{v^Tu}
 =\overline{v^TKv}/\sigma=0.
$$
Complete $v,\bar u$ to an orthonormal basis. For a remaining column $w$,
$$
v^TKw=-(Kv)^Tw=-\sigma u^Tw=0,\qquad
\bar u^TKw=u^\dagger Kw=(K^\dagger u)^\dagger w
=\sigma v^\dagger w=0.
$$
Unitary congruence therefore splits off
$\left(\begin{smallmatrix}0&-\sigma\\ \sigma&0\end{smallmatrix}\right)$.
Induction gives paired singular values $\sigma_1,\ldots,\sigma_n$ and
$|\operatorname{Pf}K|=\prod_j\sigma_j$.

At an invertible skew matrix, differentiation of
$\det K=(\operatorname{Pf}K)^2$ gives
$$
\mathrm d\operatorname{Pf}(K)[E]
=\frac{\operatorname{Pf}K}{2}\operatorname{Tr}(K^{-1}E).
$$
The trace-norm inequality and the paired singular values imply
$$
\begin{aligned}
|\mathrm d\operatorname{Pf}(K)[E]|
&\le\frac12\prod_j\sigma_j\,
          \left(2\sum_i\sigma_i^{-1}\right)\|E\|\\
&=\sum_i\left(\prod_{j\ne i}\sigma_j\right)\|E\|
\le n\|K\|^{n-1}\|E\|.
\end{aligned}
$$
Both the derivative and its bound extend to singular matrices by
continuity of the polynomial and the norm. Integrate along
$K+t(\widetilde K-K)$, $0\le t\le1$, whose norm is at most $R+e$.
This proves (2.1). The factor $n$ is sharp in the derivative at $n$
identical unit skew blocks.

## 3. Explicit body and source errors from the solve residual

### Source-free body

The exact site matrix satisfies $\|D_{\rm in}\|\le2$. The approximation
$2-4BX_B$ has error at most $4M\eta$. Use $n=6V$ in (2.1) and
$|\operatorname{Pf}(2C)|=2^{6V}$:
$$
\boxed{
\left|
\frac{\operatorname{Pf}(C\widetilde D_{\rm in})}
     {\operatorname{Pf}(2C)}
-
\frac{\operatorname{Pf}(CD_{\rm in})}
     {\operatorname{Pf}(2C)}
\right|
\le12VM\eta(1+2M\eta)^{6V-1}.}                    \tag{3.1}
$$
The displayed approximate skew form means the antisymmetrized form if
the computed columns do not exactly preserve the transpose identity.

The exact normalized site Pfaffian is nonnegative. For a positive
numerical body weight, take the modulus of the approximate normalized
Pfaffian. The inequality $||z|-p|\le|z-p|$ for $p\ge0$ retains (3.1).
This operation specifies a controlled approximation of the integral; it
does not define a new exact fermion theory.

If $\eta\le1/(12VM)$, the bound simplifies to
$$
12VM\eta(1+2M\eta)^{6V-1}
\le36VM\eta.                                      \tag{3.2}
$$
Indeed $(1+1/n)^n\le\sum_{j=0}^n1/j!<3$ for $n\ge1$. One can bound the
tail after $j=2$ by $\sum_{j=3}^\infty(2\cdot3^{j-2})^{-1}=1/4$.

### Arbitrary fixed finite source list

Set the auxiliary row scale to $R=2M\max(1,\|F\|)$. Congruence by
$\operatorname{diag}(\mathbf1,R^{-1}\mathbf1_{2k})$ multiplies the
bordered Pfaffian by $R^{-2k}$. This is solely a bound on the original
coefficient; it makes no change to its source normalization.

The four blocks of the exact scaled matrix have norm bounds
$$
\begin{pmatrix}
2&2M\|F\|/R\\
2M\|F\|/R&M\|F\|^2/R^2
\end{pmatrix}
\le
\begin{pmatrix}2&1\\1&1/4\end{pmatrix}.
$$
The spectral norm of the latter matrix is at most its maximal row and
column sums, hence at most three. Equation (1.2) bounds the four error
blocks by
$$
\eta
\begin{pmatrix}
4M&2M/R\\
2M\|F\|/R&M\|F\|/R^2
\end{pmatrix}
\le
\eta\begin{pmatrix}4M&1\\1&1/4\end{pmatrix}.
$$
Their operator norm is at most $5M\eta$. Antisymmetrization commutes
with the real diagonal congruence and retains this error bound.

Applying (2.1) at size $12V+2k$ gives
$$
\boxed{
\left|
\frac{\operatorname{Pf}(\text{computed border})
      -\operatorname{Pf}(\text{exact border})}
     {\operatorname{Pf}(2C)}
\right|
\le
\frac{(2M\max(1,\|F\|))^{2k}}{2^{6V}}
(6V+k)(3+5M\eta)^{6V+k-1}5M\eta .}                \tag{3.3}
$$
The same argument bounds the modulus of the exact normalized source
coefficient by
$$
\frac{(2M\max(1,\|F\|))^{2k}}{2^{6V}}\,3^{6V+k}.
                                                               \tag{3.4}
$$
These bounds remain finite on every allowed kernel stratum. In
particular they do not estimate a source numerator by a product of the
vanishing source-free Pfaffian and an undefined inverse.

## 4. Including heat-weight error and the quantum normalization

Suppose the computed positive gapped heat weight obeys
$$
|\log\widetilde{\mathcal W}(L)-\log\mathcal W(L)|\le\theta .
$$
Write $E_0$ for the right side of (3.1), $E_F$ for (3.3), and $C_F$ for
(3.4); these are numerical error bounds, not new action parameters.
At each gauge field the absolute unnormalized errors, after dividing
by the exact $\mathcal W(L)$, are at most
$$
\begin{aligned}
\text{body:}\quad &(e^\theta-1)+e^\theta E_0,\\
\text{source:}\quad &(e^\theta-1)C_F+e^\theta E_F .
\end{aligned}                                                   \tag{4.1}
$$
The first line uses the exact normalized site Pfaffian bound $0\le p_N\le1$.
For a source paired with a bounded gauge test $|O|\le1$, the same second
line applies. Multiply by the **original** gauge exponential and
integrate with Haar measure. This gives absolute errors for the
partition function and for the original source numerator through all
nonconstant gauge fields and all topological sectors.

In particular the integration costs the existing envelope
$$
\frac{\int e^{-S_g/g^2}\mathcal W(L)\,dU}{Z_N(0)}
\le e^{C_KV}
$$
at $g^2=K/\log N$, established in
[the infrared-source analysis](infrared_gluino_sources.md#2-suppression-at-a-fixed-cutoff-and-a-quantitative-shrinking-window).
Thus the algebraic stability bound must be accompanied by normalization
control. This note does not replace $C_K$ or $M$ by invented numerical
values on the full measure.

There is a useful fully a posteriori form. Let $\widetilde Z>0$ and
$\widetilde J$ be computed scalar partition and source integrals,
including their chosen numerical quadrature. Suppose certified absolute
errors are $|Z-\widetilde Z|\le E_Z$ and $|J-\widetilde J|\le E_J$.
If $\widetilde Z>E_Z$, then
$$
\begin{aligned}
\frac{J}{Z}-\frac{\widetilde J}{\widetilde Z}
&=\frac{J-\widetilde J}{Z}
 +\frac{\widetilde J}{\widetilde Z}
        \frac{\widetilde Z-Z}{Z},\\
\boxed{
\left|\frac{J}{Z}-\frac{\widetilde J}{\widetilde Z}\right|
&\le
\frac{E_J+|\widetilde J/\widetilde Z|E_Z}
     {\widetilde Z-E_Z}.}
\end{aligned}                                                   \tag{4.2}
$$
This formula can combine the solve, heat, integration-domain and
quadrature errors when each has been separately certified. A bound on
the partition error alone does not certify a source integral.

For exact integrals of the two nonnegative numerical body weights, an
$L^1$ unnormalized density error $E$ also gives
$$
|\langle O\rangle-\langle O\rangle_{\rm numerical}|
\le2\|O\|_\infty E/Z .
$$
This last statement requires a density error, not merely an upper bound
on the signed difference of the two partition functions.

## 5. A uniform tolerance schedule, with its computational cost explicit

For a fixed finite source list, suppose $\|F\|$ is bounded by a fixed
power of $N$, as in the existing physical-source theorem. Use the
volume-independent gapped inverse bound, and certify the full solve
residual and heat-log error uniformly on the admissible domain at
$$
\eta_N\le N^{-V},\qquad\theta_N\le N^{-V},\qquad V=N^4.
$$
Equations (3.1), (3.3) and (4.1), the normalization envelope, and the
bound on the exact normalized source coefficient yield
$$
\sup_{|O|\le1}
|\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{\rm numerical}
 -\langle O(F\lambda)_1\cdots(F\lambda)_{2k}\rangle|
\le N^{-V}e^{C_{K,F,M}V}
\le N^{-V/2}                                      \tag{5.1}
$$
for sufficiently large $N$. Any retained quadrature error must be added
separately. The last inequality follows when
$\log N\ge2C_{K,F,M}$. Products of the finitely many polynomial
prefactors and exponential envelopes are absorbed into that displayed
constant, independently of $N$.

This is a sufficient, very expensive accuracy schedule. It does not
assert an efficient algorithm attaining it, an explicit numerical value
of the inherited full-measure constants, or convergence of the target
correlations as the physical spacing changes. It controls computational
error relative to the original theory at each cutoff. In particular
one cannot turn the open physical inverse-moment problem into a theorem
by declaring an inaccurate iterative solve to have converged.

For a finite linear combination of the physical Ward insertions, apply
the source bound to each term with its existing coefficient. The
resulting sum controls the numerical evaluation of that Ward defect.
It is not a proof that the exact defect itself vanishes, and it does
not control an unspecified full BV source hierarchy.

## 6. Exact replay

Run:

~~~sh
python3 -I -B n1/quantum_solver_certificates.py
~~~

The code checks the complete four-by-four Pfaffian polynomial and its
derivative, the sharp dimension factor, the actual twelve-component
SU(2) Schur block, and its bordered two-source coefficient. A finite
Neumann polynomial supplies a nonzero exact full-column residual.
At the physical kernel $d=0$ the source-free Pfaffian is zero, while the
fully saturated twelve-source bordered Pfaffian ratio, before multiplication
by $W(L)$, equals $-1/64$ in the
original block convention. The code also checks normalization through a
small positive control ensemble and rejects a nonpositive certified
denominator. That finite control ensemble is not substituted for the
compact Haar measure.

All numerical comparisons in the replay are rational. The universal
operator and integration bounds use the written proof, rather than an
extrapolation from sampled matrices. The code supplies certificate
evaluators; it does not perform the complete high-dimensional gauge
quadrature.
