# Complete Wilson fine-source output on the determinant module's common domain

**24 November 2026. C04 proof packet for independent review.**

Use all operators, mass and hopping normalizations from
[gap_and_locality.md](gap_and_locality.md), and the common coefficient
radius and local kernel algebra from
[determinant_local_norm.md](determinant_local_norm.md).
Every fine and coarse Majorana variable remains present.

## 1. Exact source-inclusive Gaussian integration

For any finite ordered list of full fine spinor rows, write its
odd source combination as \(\eta\). With sources coupled on the
left, the exact integration of the physical block kernel is

$$
\begin{aligned}
&\int\frac{\mathrm d\psi}{\operatorname{Pf}C_{\mathrm{fine}}}
e^{-\psi^TCD_W\psi/2}
\frac{e^{-\frac32(\chi-Q\psi/\sqrt3)^TC
                         (\chi-Q\psi/\sqrt3)}}
     {\operatorname{Pf}(3C_{\mathrm{coarse}})}
e^{\eta^T\psi}
\\
&=
\frac{\mathcal W_f}{\operatorname{Pf}(3C_{\mathrm{coarse}})}
e^{-\chi^TCD_{\mathrm{out}}\chi/2}
\exp\left[
\sqrt3\,\eta^TGQ^\dagger\chi
-\frac12\eta^TGC^{-1}\eta
\right].
\end{aligned}                                                  \tag{1}
$$

The symbol \(\eta\) in this display includes the specified fine
test rows. Completing the full fine quadratic form proves (1).
The right-hand side is a density relative to canonical
\(\mathrm d\chi\). If the coarse measure is
\(\mathrm d_C\chi\), replace its scalar denominator
\(\operatorname{Pf}(3C_{\mathrm{coarse}})\) by \(3^{6V_c}\).
It is an identity of finite exterior polynomials and is valid even
when \(D_W\) or \(D_{\mathrm{out}}\) is singular.
The fine scalar \(\mathcal W_f\), its orientation and all constant
normalizations are exactly those of the determinant module.

All fine moments are the full Wick polynomial with mean
\(\sqrt3\,GQ^\dagger\chi\) and covariance \(GC^{-1}\).
Replacing that polynomial by its mean would omit contractions
and would not give (1).

## 2. A factorial-free bound for every finite source family

In this section the displayed constant \(M=2592\) applies to real
compact gauge links. On the common complex link chart of the
determinant module, the complete statements (2)--(5) hold with
every occurrence of \(M\) replaced by \(2M\), since the analytic
fine inverse has norm below \(2M\) there. The same replacement
applies to the extensive coarse-Gaussian bound below. No new
source-dependent chart is introduced. Section 3 gives the stronger
local coefficient estimates on that common chart.

For arbitrary full fine rows \(f_1,\ldots,f_{2k}\), the zero-mean
fine Gaussian moment obeys

$$
\left|
\operatorname{Pf}[f_i^TGC^{-1}f_j]_{i,j=1}^{2k}
\right|
\le M^k
\sqrt{\det[\langle f_i,f_j\rangle]_{i,j=1}^{2k}}
\le M^k\prod_j\|f_j\|_2.
\tag{2}
$$

Orthogonalize the complete row map and use Pfaffian congruence.
Its compressed covariance has norm at most \(M\), so its
Pfaffian has modulus at most \(M^k\); the congruence determinant
is the square root of the Hermitian Gram determinant.
Dependent rows follow by continuity. This argument estimates the
complete Pfaffian and introduces no Wick-pairing factorial.

For source weights \(\rho_j\ge0\), summing all even source subsets
at \(\chi=0\) gives

$$
\sum_{I:\,|I|\ {\rm even}}
\left|\operatorname{Pf}[f_i^TGC^{-1}f_j]_{i,j\in I}\right|
\prod_{i\in I}\rho_i
\le
\cosh\left(\sqrt M\sum_j\rho_j\|f_j\|_2\right).
\tag{3}
$$

For the full conditional output with retained \(\chi\), use the
exterior decomposition norm in which a retained linear row has
size \(h\) times its Hilbert norm. The mean row has size at most
\(\sqrt3\,Mh\|f_j\|\), and each contracted row costs
\(\sqrt M\|f_j\|\) by (2). Summing over the contracted subsets
therefore yields

$$
\|\operatorname{Wick}(f_1\psi\cdots f_n\psi)\|_h
\le(\sqrt3\,Mh+\sqrt M)^n\prod_j\|f_j\|_2.                  \tag{4}
$$

The complete source coefficient norm is consequently bounded by

$$
\boxed{
\sum_I
\|\operatorname{Wick}(\{f_i\psi\}_{i\in I})\|_h
\prod_{i\in I}\rho_i
\le
\exp\left[
(\sqrt3\,Mh+\sqrt M)
\sum_j\rho_j\|f_j\|_2
\right].
}
\tag{5}
$$

Every degree is included. The dependence on the complete weighted
source-row sum is displayed. A nonvanishing source at every site
has an extensive row sum; no volume-independent bound for that
different source family is claimed.

The entire coarse quadratic in (1) also remains exact. Its
operator norm is at most \(3+3M\), so its complete exterior norm
has the explicit extensive bound
\[
\|e^{-\chi^TCD_{\mathrm{out}}\chi/2}\|_h
\le e^{6V_c h^2(3+3M)}.
\]
Its local coefficient information is stronger and is given next.

## 3. Rooted derivatives of all quadratic and mixed kernels

Use the exact analytic kernel norm (4) of the determinant note,
with the same \(a,\rho,K\), and put \(R=4\rho e^{16a}\).
The actual path expansion of \(Q\) and \(Q^\sharp\) gives

$$
\|Q\|_{4\rho,a}\le9e^{8a+24R},
\qquad
\|Q^\sharp\|_{4\rho,a}\le\frac19e^{8a+24R}.
\tag{6}
$$

There are 81 input sites with coefficient \(1/9\) in a coarse
row and only one coarse output in a fine row of \(Q^\sharp\).
The endpoint distance is at most eight, the path has at most
eight link factors, and its full three-coordinate series is
bounded by \(e^{24R}\). These facts prove (6), including every
nonlinear link degree.

Submultiplicativity and the determinant module's bound
\(\|G\|_{4\rho,a}\le8K/7\) give

$$
\begin{aligned}
\|D_{\mathrm{out}}\|_{4\rho,a}
&\le3+\frac{24K}{7}e^{16a+48R},\\
\|GC^{-1}\|_{4\rho,a}&\le\frac{8K}{7},\\
\|\sqrt3\,GQ^\sharp\|_{4\rho,a}
&\le\frac{8\sqrt3K}{63}e^{8a+24R}.
\end{aligned}                                                  \tag{7}
$$

The last is the full fine-to-coarse mean kernel.
The reverse source endpoint obeys the corresponding bound with
the row normalization of \(Q\) in (6).
Pairing a kernel with specified localized test rows multiplies
the bound by their stated weighted row norms. Summing over a
family of local endpoints requires bounded weighted endpoint
density; (5) separately handles an arbitrary finite family.

Every Taylor coefficient in (7) carries the connected-network
weight for both endpoints and all differentiated gauge links.
Thus (7) proves rooted derivatives of every order, including
repeated links, coincident endpoints, and derivatives of the
averaging map itself. In explicit derivative form, differentiate
\(G\) by
\(\partial G=-G(\partial L)G\), take all ordered partitions
of the derivative list, and also differentiate both endpoint
averages. The convergent norm (7) bounds that complete sum.

## 4. Bordered coefficients at physical zero modes

Let \(F\) be an ordered set of \(2k\) arbitrary fine rows.
After the retained coarse Berezin integration, its coefficient
is the fine scalar in (2) of the determinant note times the
Pfaffian of the complete skew border

$$
\begin{pmatrix}
CD_{\mathrm{out}}&
\sqrt3\,C QG C^{-1}F^T\\
-\sqrt3\,F GQ^\dagger&
FGC^{-1}F^T
\end{pmatrix}.
\tag{8}
$$

No inverse of the coarse block appears. To check the normalization,
first keep the full fine/coarse augmented matrix

$$
\begin{pmatrix}
CL&-\sqrt3\,C Q^\dagger\\
-\sqrt3\,C Q&3C
\end{pmatrix}.
\tag{9}
$$

Eliminating its coarse block gives \(CD_W\) and the factor
\(\operatorname{Pf}(3C)\). Eliminating its fine block gives
\(CD_{\mathrm{out}}\) and the factor \(\operatorname{Pf}(CL)\).
The same elimination with source rows attached to the fine
variables gives (8). Polynomial continuation proves the
identity on every singular stratum of \(D_W\) and
\(D_{\mathrm{out}}\).

Thus zero vacuum coefficients and zero-mode-saturating insertions
are transported rather than divided out. The determinant and
source estimates use precisely the same complete compact
gauge domain, mass interval, and analytic radius.

## 5. Completion scope

Equations (1)--(8) close the source-inclusive fine integration
required by C04: exact normalization, factorial-free finite
source bounds, full local quadratic/mixed-kernel derivatives,
and every retained zero-mode coefficient.

This is a fine-integration theorem. The remaining compact
gauge integration can generate all higher Grassmann degrees.
It is not replaced by its conditional mean Dirac matrix,
and no physical continuum source ratio is inferred from (5).
