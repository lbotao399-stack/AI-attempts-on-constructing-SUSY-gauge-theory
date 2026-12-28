# The central gauge term when reducing the extended ghosts

In [Cubic reduction section 4](higgs_cubic.md) write $w=(v,0,0)$ for three adjoints, or $w=v$ for one adjoint. Keep $H=Z_G(v)$, so $v$ belongs to the center of $\mathfrak h$ and is fixed by every component of $H$. The residual light matter consists of adjoints of $H$. We apply [the compact extended lift](extended_lattice.md) to the **filtered** choice. Its source transfer has one additional term absent for a single $\mathcal N=1$ ghost. This term can grow linearly in the background even though every projected physical transformation converges.

## 1. Splitting the gauge ghost

Use exactly the frames, physical variables and cutoffs of [Higgs BV](higgs_reduction_bv.md). Use $V_0=Q+P_\tau$ of Extended lattice in the formula for the slice velocity $\omega$, with the variation of the first real scalar selecting the orbit. Retain the full adapted ghost chart $\alpha=sn$, $c'=c_H-\omega$. With $s c=c^2+k$ from Extended lattice (3), (5) of Higgs BV now reads
$$
       s c_H=c_H^2+\operatorname{pr}_{\mathfrak h}
          \left(\omega^2+k'-a^{-1}da(\mathcal F)\right),\qquad
          k'=\operatorname{Ad}_{a^{-1}} k .                         \tag{1}
$$
The projected formula uses the $H$-frame fields and their transports including the moving-frame fermions. Both $k'$ and $\mathcal F=s^2 n$ are independent of the gauge ghosts. Moreover $T_I M=0$ of [Clifford (4)](extended_clifford.md) annihilates the principal spin derivative of every orbit velocity. Thus the quadratic-antifield proof and the exact two steps of the density projection in Higgs BV section 3 continue to hold with (1). This includes the gauge-ghost antifield. Denote the resulting map by $\mathcal P_R$, with the normalization of Reduction (4) or Cubic reduction (3) as appropriate.

Write $b_I$ for the six real-contour coordinates of $w$ as defined in Clifford section 1, or their two retained components in the one-adjoint theory. Each $b_I$ is proportional to $v$. Define the **known** ghost term
$$
              k_{{\rm bg},x}=gR\,V_x^I b_I,\qquad
                   K_R=-\sum_x\langle c_{H,x}^*, k_{{\rm bg},x}\rangle .
                                                                    \tag{2}
$$
There is no complex conjugation in this formula. The $V_x^I$ use the internal bilinears of the commuting ghosts in the same basis as the scalar coordinates.

## 2. Source limit

Write $\widehat\rho_R=\zeta_R\rho_R$ for the cut large density and let $S_R,S_H$ be the large and small **extended** source exponents, with (3) of Extended lattice on the respective groups. In weighted residual coefficients as in Higgs BV (1),
$$
       J_R:= e^{-K_R}\,\mathcal P_R(\widehat\rho_R e^{S_R})
                        =\rho_H e^{S_H}+O(R^{-1}).                   \tag{3}
$$
The exponential on the left is applied before estimating any coefficients. Expanding the unshifted expression first can produce arbitrary powers of $R$ on the gauge-ghost sources.

To verify (3) take $n=\alpha=0$ as in Higgs BV. The projection of the first term of $k'$ in (1) is $k_{\rm bg}$ plus the usual light scalar term **exactly**. All the scalar offsets in $\mathfrak m$ drop from that projection. The $\ell$ and curvature terms in $k'$ project to their smaller-theory values up to the same polynomial error as the physical rows. A useful check for the extended transformation is the projection of (1) of Extended lattice. In a mixed curvature the contribution of a transported $R v$ to the first order in $X_e/R$ lies in $\mathfrak m$, and is killed by $\operatorname{pr}_{\mathfrak h}$. In an internal curvature the bracket of a background with a light field is zero, and the bracket with any broken component is in $\mathfrak m$. All the remaining broken scalar entries are at most a fixed polynomial times $R^{-1}$ in the rescaled coordinates of Cubic reduction. Hence the projected $Q\Psi$ also converges. The velocity $\omega$ is $O(R^{-1})$ with polynomial losses, and $\operatorname{pr}_{\mathfrak h}[\omega,R v]=0$. The light equation tensor is precisely $M$ on the retained adjoint colors.

This proves convergence of the projected exponent **after subtracting (2)**. Use the same dominated argument and, for the Hessian masses, the parity of the rescaled $B$ spinors in Cubic reduction. The exponent (2) is independent of every integrated variable, so one may remove it before all estimates. This gives (3), including fixed light derivatives.

## 3. The chain equation and its interpretation

Because $K_R$ uses only gauge antifields and rigid spin variables, $\Delta_H K_R=(K_R,K_R)=0$. The correct identity is
$$
       e^{-K_R}\mathcal P_R\Delta_G(\widehat\rho_R e^{S_R})
                           =\Delta_H J_R+(K_R,J_R).                \tag{4}
$$
It follows from the projected chain identity before shifting and the BV product rule. In the absence of additional ghost insertions the last term has a particularly simple form. In compact link notation it equals
$$
          -\sum_{e=(x,y)}
             \left\langle h_e^*,\,k_{{\rm bg},x} h_e-
                                   h_e k_{{\rm bg},y}\right\rangle J_R .
                                                                    \tag{5}
$$
Indeed $S_R$ has no $z^*$ coefficient and after frame projection the only remaining $c_H$ dependence is its usual $H$ action and $c_H^2$. The infinitesimal action of $v$ on the retained site fields and on $c_H$ is zero. On the link it has the two endpoint actions, since the projection in (6) of Reduction is $H$-biequivariant. The negative sign comes from the odd derivative passing the link antifield in the linear lift. The same identity is valid before integrating the broken fields at zero broken antifields. With an extra cochain include its bracket with $K_R$ as well.

For **rigid** ghosts $V_x^I$ is the same at every site including across the AP seams. Since every $h_e$ fixes $v$, (5) is then identically zero. In this case the shifted defect converges to $\Delta_H(\rho_H e^{S_H})$. Equivalently on source coefficients insensitive to the constant central ghost-antifield slot, one can test with $\sum_x\langle c_{H,x}^*,v\rangle=0$. This does not claim that the constant central Chevalley–Eilenberg ghost is exact on the entire source complex. It identifies the trivial gauge rotation on the light physical algebra.

For **local** ghosts the gradients of $V_x^I$ generally do not vanish. To obtain the reduced Ward equation use the left side of (4) **minus** (5). It equals $\Delta_H J_R$ exactly, hence is closed and has the same $O(R^{-1})$ approximation to the reduced defect. If a source measures a central link, choosing two distinct endpoint bilinears detects the term removed. The common global substitution alone would miss this local contact. This interpretation concerns the weighted compact integrals. The absence of a central term in [the physical free charges](extended_abelian.md) uses their neutral, local test space and does not eliminate (2) before the projection.
