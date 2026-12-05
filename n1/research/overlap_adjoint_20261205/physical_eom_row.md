# Localizing the coefficients of a mass insertion through the fine equations of motion

Issue #305, C14. Input `b11b1bf1`, with the [smooth physical mass](smooth_physical_mass_locality.md). Li Botao, operator. OpenAI Codex, derivation. The filter there represents the positive mass by the adjoint times itself of the row $Q_b F_{\rm even} fH/\sqrt{bc}$ on the original fine Hilbert space. Here we give a finite-range smooth construction of the coefficients multiplying the original fine Dirac operators $D$ and $D^*$. The resulting change of the **undivided** mass Pfaffian has a relative logarithmic cost smaller than every fixed inverse power of $b$, including near a saturated kernel.

### Exact right factor of the fine Dirac operator

Use the same $A,B,H,S,F_{\rm even}$ and $R=BG A^{-1}$ as in the [two-sided mass comparison](physical_chiral_mass.md). For the smoothing parameter $h$ put $S_h=h+(1-h)S$. The two identities
$$
 1-F_{\rm even}H
   =\tfrac12(A^{-1}D+A^{-*}D^*),\qquad
 S H=R D
$$
hold also at a Dirac zero: use $G^2=A-D=A^*-D^*$ for the first and $1-A^{-1}G^2=A^{-1}D$ for the second. The unitary $2D-1$ gives $D^*=(2D-1)^*D$. Since $S$ is normal and satisfies the same overlap circle, $1-f=(1-h^2)(S_h^*S_h)^{-1}S^*S$. Consequently the row satisfies the exact identity
$$
 Q_b F_{\rm even} f H=Q_b-Q_b J D,\qquad
 J=\tfrac12[A^{-1}+A^{-*}(2D-1)^*]
        +(1-h^2)F_{\rm even}(S_h^*S_h)^{-1}S^*R.                         \tag{1}
$$
Neither the right factorization nor the following approximation divides by $D$.

### Finite-range approximations of the coefficients

Take the least ternary $\ell\ge\beta^{1/4}$ and $h=\ell^{20}/b$. Eventually $1/b\le h<1/2$. Below constants are uniform in the admitted fields and $\log b\le C_{K_0}\ell^4$. All matrix products below use their displayed order.

Use the [Wilson sign hopping series](marked_locality.md) through order $\lceil\ell^5\rceil$ in the original half-overlap to form $D_{\rm app}$. Its norm difference from $D$ is at most $C e^{-c_0\ell^5}$, since on the real support $\|1-H_{\rm Wilson}^2/256\|\le511/512$ and the inverse-square-root binomial coefficients are at most one. Each retained path has length at most $2\lceil\ell^5\rceil+1$. For large cutoff $A_{\rm app}=D_{\rm app}+G^2$ obeys $\operatorname{Re} A_{\rm app}\ge c_1\ell^{-2}$ and $\|A_{\rm app}\|\le C_1$ by original coercivity. With $\tau=(c_1/C_1^2)\ell^{-2}$, squaring the norm on a unit vector gives $\|1-\tau A_{\rm app}\|^2\le1-(c_1/C_1)^2\ell^{-4}$. Use
$$
 \tau\sum_{\substack{0\le n<\lceil\ell^9\rceil\\\mathrm{inverse\ series}}}
           (1-\tau A_{\rm app})^n
$$
as the approximant to $A^{-1}$. Its tail is bounded by $C\ell^2\exp(-c_2\ell^5)$, using the geometric series, and the inverse difference between $A_{\rm app}$ and $A$ costs $C\ell^4\exp(-c_0\ell^5)$. The entries of $G,B,H$ within each cell use the links in that cell and a fixed plaquette collar. Thus the approximant, its adjoint, and the resulting approximants to $R,F_{\rm even},S$ have kernel range and link-dependence radius at most $C\ell^{14}$ measured from their output site. Indeed the radii add under a product; for an adjoint they grow by at most another fixed factor by reversing the range. Their operator errors are bounded by a fixed polynomial in $\ell$ times $\exp(-c_3\ell^5)$ for fixed $c_3>0$.

Use $S_{\rm app}$ for that approximant to $S$. Since $\|1-S\|\le1$ and its approximation error is eventually at most $h/2$, one has $\|(1-h)(1-S_{\rm app})\|\le1-h/2$. Approximate $S_h^{-1}$ by
$$
 \sum_{\substack{0\le n<\lceil\ell^5/h\rceil\\\mathrm{inverse\ series}}}
               [(1-h)(1-S_{\rm app})]^n .
$$
The tail costs at most $2h^{-1}\exp(-\ell^5/2)$. Replacing $(h+(1-h)S_{\rm app})^{-1}$ by $S_h^{-1}$ costs at most $2h^{-2}\|S_{\rm app}-S\|$. Taking this approximant times its adjoint in that order approximates $(S_h^*S_h)^{-1}$. Substitute these matrices into (1), retaining every original cell factor and $Q_b$. Call the resulting approximation of $Q_b J$ the row $J_{\rm loc}$. Its operator error is at most $Cb^P\exp(-c_4\ell^5)$ for a fixed $P$ since (1) contains a fixed number of outer factors with polynomial bounds. This is at most $C_k b^{-k}$ for every fixed positive integer $k$. Each terminal block's piece of $J_{\rm loc}$ uses only fine endpoints and gauge links within distance $C\ell^{19}/h=C b/\ell$ of that original block. It is smooth and gauge covariant. Both properties follow term by term from the finite polynomials in the actual local matrices. The physical collar width divided by $b$ tends to zero.

### Relative error in the original massless integral

Let $Y_{\rm loc}$ be the chirality-even part of $Q_b-J_{\rm loc}D$. Explicitly, with chirality on each corresponding spin space, it is
$$
 Y_{\rm loc}=Q_b-\tfrac12\left(J_{\rm loc}D+
        \mathrm{chir}_{\rm term}J_{\rm loc}\,\mathrm{chir}_{\rm fine}D^*\right).
$$
Both coefficient rows multiplying the original $D,D^*$ have the strict locality just proved. Those Dirac operators keep the full overlap tails. The row also preserves adjoint quaternionic reality because the real-coefficient hopping series and all intervening operations do. To compare it to the original filtered row $Y=Q_bF_{\rm even}fH$, note that $Y$ is already chirality even. Their difference is $L D$ with $\|L\|\le\|Q_bJ-J_{\rm loc}\|$: after the chirality projection, rewrite $D^*=(2D-1)^*D$ and use unitarity. In particular the two rows agree exactly on $\ker D$. The fine mass $Y_{\rm loc}^*Y_{\rm loc}/(bc)$ preserves charge transpose, is positive, and has rank at most $r$; its norm is at most $C\ell^2/b<1$ eventually. Unlike $Y^*Y$, this approximation need not have range in $\operatorname{ran}G$.

At the given original field take $D_m=m+(1-m)D$, $0<m<1$, and $K_m=D_m^{-1}-1$. On a squared singular slot $u$ of $D$ we have
$$
 |D K_m|^2=\frac{u(1-m)^2(1-u)}{u+m^2(1-u)}\le1.
$$
Normality gives the same for $K_mD^*$. The Hermitian part of $K_m$ is nonnegative. Thus $c1+b^{-1}Y K_m Y^*$ and its counterpart for $Y_{\rm loc}$ have inverse norm at most $1/c$. Their difference costs at most $b^{-1}(\|Y\|+\|Y_{\rm loc}\|)\|L\|$, uniformly in $m$, by expanding the row difference on each end. Each of the two determinant ratios consequently has square root at most $\exp(C_{k,r} b^{-k})$ for every fixed $k$. Multiply both sides by the original regularized Pfaffian before letting $m\downarrow0$, by the Sylvester identity for the positive rank-$r$ mass as in the physical mass theorem. This proves the same two-sided factor for $p(D_{Y_{\rm loc}^*Y_{\rm loc}/(bc)})$ and $p(D_{HfMfH})$, pointwise through simultaneous zeros and after integration with the original gauge measure. It also retains their exact kernel pairing.

At $h=\ell^{20}/b$ equation (1) of the [smooth mass proof](smooth_physical_mass_locality.md) compares the latter density times $c^{r/2}$ with $T_b$ at relative logarithmic cost $C_r(\ell^2/b+\ell^{-18})$. The finite-range coefficient construction thus preserves equivalence to the original physical source criterion. Absolute control of the normalized integral still requires its gauge average in units of $Z_0$.
