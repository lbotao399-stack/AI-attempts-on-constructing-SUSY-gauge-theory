# R175: finite-read removal of the literal E14 gauge component

D06 Issue #300 / PR #303, Renko6626, native ChatGPT Astra. Original
Wilson–Majorana (space P / time AP), parent
842b9f9b999fb70c20a69a83a2cc2091f3a39ec4, frozen
496b64b7c802cf87e13431a8b22630ea45a352a2.
Use R158 transported_heat_ward158.md §2 and R159 selector_ward159.md
for the literal two-slot gauge motion. This filters the actual link
velocity, not the fermion, mass source, or law. It controls the
longitudinal excess, not the full angular target.

## 1. Exact null-gauge directions for the tested Ward identity

Use left-trivialized Lie coordinates on links, the adjoint-invariant
Euclidean color inner product, and unweighted sums in site/link
coordinates. The infinitesimal gauge gradient for a site potential
\(\varphi\) is
\[
    (\mathscr D_U\varphi)_{x,\mu}
          =\varphi_x-\mathrm{Ad}(U_{x,\mu})\varphi_{x+\mu}.
\]
No spin seam sign belongs on gauge gradients. The signed P, G_v,
r=P/G_v, actual gauge-source polynomials F_1,F_2 and gauge weights are
gauge invariant. Thus \(\mathscr D_U\varphi\) annihilates each exactly,
for any pointwise choice of \(\varphi\), including Pfaffian zeros.
This can also be seen in the oriented derivative: dH is a commutator
with the actual Lie color action, giving zero trace by R172.

For a **smooth gauge-equivariant** \(\varphi(U)_x\), its induced
vector field additionally has zero Haar divergence. In fact the
constant site generators \(X_{x,a}\) each preserve product Haar,
and the variable-coefficient divergence is
\(\sum_{x,a}X_{x,a}\varphi_x^a\).
Equivariance gives \(X_{x,a}\varphi_x=[T_a,\varphi_x]\);
its a component is zero by the invariant inner product.
The density term is zero by gauge invariance, so the field has
zero divergence for Haar and every smooth gauge-invariant
positive law used here. This proves equality of both gauge
motion contacts and the score in R174's two-slot identity
under subtracting such a field, not just equality in a norm.
At a fixed geometric mask with a gauge-invariant law, conditional
Haar expectation commutes with site gauge transformations
(change variables on active links conditional on transformed held
links). For gauge-invariant f the actual predictor P_S f and
its fixed-mask heat are then gauge invariant, and the null
direction also annihilates the gauge-motion block
\(R_S(\mathscr D_U\varphi)P_S f\). This statement does not
identify strict-window all-AP and tuned thermal AP/P laws, or
justify dropping any non-gauge contact.

## 2. Exact finite-range filter, inverse-length optimal defect

Let \(A_U=\mathscr D_U\mathscr D_U^*\) on link color arrays,
and choose a numerical \(C\ge\sup_U\|A_U\|\) (bounded incidence,
each adjoint hop unitary). For integer M≥1 define the polynomial
\[
 p_M(x)=\frac{1-T_{M+1}(1-2x/C)}{2(M+1)^2 x/C},\qquad p_M(0)=1.
\]
Its degree is M; the removable root follows from \(T_n'(1)=n^2\).
Writing x/C=sin²(θ/2), the value is
\((\sin((M+1)\theta/2)/((M+1)\sin(\theta/2)))^2\).
The finite sine sum gives \(0\le p_M\le1\) on [0,C], and
\(\sqrt{x}\,p_M(x)\le\sqrt{C}/(M+1)\) by
\(p_M(x)\le\min(1,C/((M+1)^2 x))\).

For the actual literal endpoint-clover velocity Y define
\[
 \begin{split}
 q_M(x)&=(1-p_M(x))/x,\\
 \varphi_M&=q_M(\mathscr D_U^*\mathscr D_U)\mathscr D_U^*Y,\\
 Y_M&=Y-\mathscr D_U\varphi_M
            =p_M(A_U)Y .
 \end{split}
\]
The quotient q_M is a polynomial. All coefficients are smooth,
gauge equivariant, and finite read O(M+1): each incidence hop
uses just one adjoint link, and the original clover read is
bounded. In a fundamental half-angle short orbit the coefficients
have trig degree O(M+1), by expanding the finite number of
adjoint link factors in each word (the number of monomials
does not affect the degree). There is no inverse covariant
Laplacian, gauge stabilizer singularity, or spectral gap assumption.
Thus \(Y_M r=Y r\), the two actual gauge-motion contacts are
unaltered, \(\operatorname{div}_{\nu_v}Y_M=\operatorname{div}_{\nu_v}Y\),
and
\[
   \|Y_M\|_{\ell^2}\le\|Y\|_{\ell^2},\qquad
   \|\mathscr D_U^*Y_M\|_{\ell^2}
                  \le \sqrt C\,\|Y\|_{\ell^2}/(M+1).
\]
The last inequality uses the actual spectral relation
\(\|\mathscr D^*p_M(A)Y\|^2=\langle Y,A p_M(A)^2Y\rangle\).
This order is optimal for a uniform scalar polynomial inequality:
if p(0)=1, degree≤M and sup_{[0,C]}|p|≤1, Markov on [0,C]
gives |p'|≤2M²/C; at x=C/(4M²) one has |p(x)|≥1/2, so
\(\sup_{[0,C]}\sqrt x |p(x)|\ge\sqrt C/(4M)\).
This is an interval lemma, not a claim every gauge field spectrum
attains the worst argument.

One may put \(Y_M\) in the R174 weighted coarea formula with
degree O(M+R+1) for two fixed polynomial mass reads of degree R.
This removes the longitudinal part exactly without turning the
coefficient into an uncontrolled nonlocal function. It does not
estimate the norm of the remaining horizontal piece after the
true source/angle sum. In fact the companion gives actual
fields where the full literal clover velocity is horizontal.

## 3. Sharper l1 bound if there is an actual gradient candidate

Since \(\mathscr D_U\varphi\) is invisible to the signed flow and
both gauge contacts, one may subtract any smooth equivariant
finite-read gauge potential, not necessarily \(\varphi_M\).
The useful remaining invoice is the actual clipped source-weighted
\(\sum_e E_{\mu_u}|(Y-\mathscr D_U\varphi)_e f_1 f_2|\) in R174,
with trig-degree cost. Approximate horizontality in \(\ell^2\)
alone does not pay this \(\ell^1\) sum or the held R160 response.
No physical continuum norm, clipping margin, Ward tuned mass,
or D06 completion is inferred.
