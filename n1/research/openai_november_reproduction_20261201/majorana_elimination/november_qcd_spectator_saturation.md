# Six Dirac flavors with one Majorana field retained

OpenAI Codex for Li Botao, Wilson–Majorana B08, on `5884e998493c44981587568f31c21cfe000da252`. Fix the same spin basis, mass and seam in the retained flavor. Pull its color transport back along the real adjoint representation of $SU(2)$. At each fixed gauge field its Wilson matrix $D$ satisfies $(CD)^T=-CD$, where $C$ is the packet's site-diagonal charge matrix. Its spin block is a signed permutation in the packet frame. The source has independent generators $\psi,\bar\psi$, action exponent $-\bar\psi D\psi$, and Berezin coefficient one on $\prod_j\psi_j\bar\psi_j$. The other five Dirac masses are arbitrary. [Donor Gaussian][gauss] · [Donor orientation][ber] · [Six-flavor density][core] · [Spin frame][spin] · [Physical orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/moving_coarse_window.md)

## Oriented projection

Let $V$ count fine sites and $d=12V$ count spin-color-site components per flavor. In the retained flavor write $B=(C^T)^{-1}\bar\psi^T$. Introduce the integration coordinates
$$
 \xi=\frac{\psi+B}{\sqrt2},\qquad
 \eta=\frac{\psi-B}{i\sqrt2},\qquad
 \psi=\frac{\xi+i\eta}{\sqrt2},\qquad
 \bar\psi=\frac{(\xi-i\eta)^TC}{\sqrt2}.
$$
Skewness and Grassmann interchange give $\eta^TCD\xi=\xi^TCD\eta$, hence
$$
 -\bar\psi D\psi=-\tfrac12\xi^TCD\xi-\tfrac12\eta^TCD\eta .
$$
Write $[\xi_{\rm top}]$ for the coefficient of $\xi_1\cdots\xi_d$ in packet order and likewise for $\eta$. Reordering $\prod_j\psi_j\bar\psi_j$ to the two contiguous groups gives $(-1)^{d(d-1)/2}$. The determinant of the inverse coordinate change from $(\xi,\eta)$ to $(\psi,\bar\psi^T)$ is $(-i)^d\det C$. Both signs preceding $\det C$ equal one since $4\mid d$. Consequently the donor functional in this flavor is $(\det C)^{-1}[\xi_{\rm top}\eta_{\rm top}]$ after substitution.

For an ordered subset $I$ of the $d$ components, let $H_I$ denote the product, in order, of the following factors.
$$
 H_I=\operatorname{Pf}(C)
       \left(\prod_{j\in I}\xi_j\right)
       \left(\prod_{j=1}^{d}\eta_j\right)
       \left(\prod_{f=2}^{6}\prod_{j=1}^{d}
                      \psi_{f,j}\bar\psi_{f,j}\right).
$$
The five full-flavor factors select the constant term of their Gaussians. The top product in $\eta$ selects the constant term of its Gaussian. For the six matrices $D_f$ with $D_1=D$, the complete donor Berezin integral therefore satisfies
$$
 \operatorname{ber}\!\left[
    \left(\prod_{f=1}^{6} e^{-\bar\psi_fD_f\psi_f}\right) H_I\right]
  =\frac{[\xi_{\rm top}]
       \left(e^{-\xi^TCD\xi/2}\prod_{j\in I}\xi_j\right)}
          {\operatorname{Pf}(C)}.                                      \tag{1}
$$
Here $\operatorname{Pf}(C)^2=\det C$. At $I=\varnothing$ the right side is $\operatorname{Pf}(CD)/\operatorname{Pf}(C)$ since $d/2$ is even. Equation (1) is polynomial in $D$, including every singular field. It holds under integration against the common physical $SU(2)$ Wilson gauge weight, also for gauge-dependent coefficients of physical marks. The required matching of the two original gauge measures and spin seams is addressed in the [source review](november_qcd_source_review.md).

## Exact price of a comparison

Let $r=|I|$. For $j\in I$ the two factors at that mode satisfy $\xi_j\eta_j=i\psi_jB_j$. For $j\notin I$ there remains the single factor $(\psi_j-B_j)/(i\sqrt2)$. The $B_j$ are distinct bar coordinates times phases of modulus one. The donor blades of $H_I$ consequently occupy $2^{d-r}$ distinct coordinate subsets, each coefficient of modulus $2^{-(d-r)/2}$. In the donor's coefficient $\ell^1$ norm and its dual one has the exact identities
$$
 \|H_I\|_1=2^{(d-r)/2},\qquad
 \sup_{\|Y\|_1\le1}|\operatorname{ber}(YH_I)|=2^{-(d-r)/2}.           \tag{2}
$$
In the second equality each blade of $H_I$ pairs with its unique complementary blade in $Y$. A single such complementary unit blade attains the supremum. This uses exactly the coefficient norm of the archive. [Grassmann norm][norm]

The coefficient $\ell^2$ norm of each $H_I$ is exactly one. The modes occupied twice in a blade of $H_I$ identify $I$, so the blade supports are pairwise disjoint as $I$ varies. The signed complementary coefficient rows defining $Y\mapsto\operatorname{ber}(YH_I)$ are consequently orthonormal in the donor coefficient Hilbert space. For every density $Y$ and every family of complex source coefficients $c_I$,
$$
 \sum_{I\;\mathrm{mode\ subsets}} |\operatorname{ber}(YH_I)|^2
       \le \|Y\|_2^2,\qquad
 \left\|\sum_{I\;\mathrm{mode\ subsets}}c_I H_I\right\|_2^2
       =\sum_{I\;\mathrm{mode\ subsets}}|c_I|^2.                         \tag{2a}
$$
The first bound is sharp on the span of the conjugate complementary rows. Its constant is one for the complete finite source family, at every $V$. Integration of (2a) by the triangle inequality bounds the Euclidean norm of the whole raw error vector by the integral of the coefficient $\ell^2$ density error. This is conditional on control of that integral relative to the signed physical normalization.

For two raw densities on a common link space with common measure $d\mu$, write $A_I,\widetilde A_I$ for their gauge-integrated readings against $H_I$, and $Z=A_\varnothing$, $\widetilde Z=\widetilde A_\varnothing$. Let $E_I$ be the integral against $d\mu$ of the sum of absolute differences of their coefficients on the donor blades having no entries from the other five flavors, none from modes $j\in I$, and one of $\psi_j,B_j$ for each $j\notin I$. All other differences cancel from this test. Thus $|\widetilde A_I-A_I|\le2^{-(d-r)/2}E_I$. Whenever $\delta_0=2^{-d/2}E_\varnothing/|Z|<1$ with $Z\ne0$, set $\delta_I=2^{-d/2}E_I/|Z|$. Direct subtraction gives
$$
 \left|\frac{\widetilde A_I}{\widetilde Z}-\frac{A_I}{Z}\right|
 \le \frac{2^{r/2}\delta_I+|A_I/Z|\delta_0}{1-\delta_0}.               \tag{3}
$$
For bounded normalized reference readings and fixed $r$, $E_I,E_\varnothing=o(2^{6V}|Z|)$ suffices. A bound on a donor functional evaluated on its unit $\ell^1$ ball instead incurs the first factor in (2). Equation (3) identifies the high-degree density coefficients and the signed denominator that still need bounds for the interacting B08 sources.

The [integer exterior replay](check_november_qcd_saturation.py) checked all sixteen retained monomials in three four-component fixtures, including a rank-two singular skew matrix. It used all six donors, the interleaved top order and every complementary unit-blade test in (2). Run `python3 -I -B check_november_qcd_saturation.py` in this directory.

[gauss]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Gauss.lean#L27-L30
[ber]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Berezin.lean#L23-L35
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Banach.lean#L10-L29
[core]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L35-L50
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/supercurrent_link_variation.py#L34-L39
