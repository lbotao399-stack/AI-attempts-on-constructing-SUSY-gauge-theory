# Independent review of the finite-range equation-of-motion coefficients

Issue #305, C14, input __b11b1bf1b721bee74f14a24c4ae45b7e0611a551__. I checked [the source-row equation of motion](physical_eom_row.md), blob __a20e6204aff95a45643cbc8bdbfe7d552cf31d1f__, against the [physical mass filter](smooth_physical_mass_locality.md), blob __6344ea715f4a0a27ccc95dbf71fdab2f27f75406__. The estimates below are uniform over the admitted links and include backgrounds with exact zeros of the fine overlap $D$.

### Right factorization without a fine propagator

With the manuscript's $F_{\rm even}=(\operatorname{Re}A^{-1})GB$, $H=GB^{-1}$ and $R=BG A^{-1}$, the identities $A=D+G^2$, $G^*=G$ give
$$
 1-F_{\rm even}H=\tfrac12(A^{-1}D+A^{-*}D^*),
 \qquad
 SH=B(1-GA^{-1}G)G=RD.
$$
The overlap circle gives $(2D-1)^*D=D^*$ exactly. For $S_h=h+(1-h)S$ normality and the residual circle give $S_h^*S_h=h^2+(1-h^2)S^*S$. Thus $f=h^2(S_h^*S_h)^{-1}$ and $1-f=(1-h^2)(S_h^*S_h)^{-1}S^*S$. Splitting $1-F_{\rm even}fH=1-F_{\rm even}H+F_{\rm even}(1-f)H$ proves the printed $J$ in (1), with the two Dirac factors on the right. In particular its exact row $Y=Q_bF_{\rm even}fH$ satisfies $Yv=Q_bv$ on $\ker D$.

### Finite polynomials and dependence on links

The [Wilson gap and bound](marked_locality.md) give $\|1-H_{\rm Wilson}^2/256\|\le511/512$. The inverse square-root power series has positive coefficients at most one, so the tail after $\lceil\ell^5\rceil$ terms costs at most $C(511/512)^{\ell^5}$. The finite Wilson paths have length at most $2\lceil\ell^5\rceil+1$. The perturbation to $A$ is this same norm error, whereas $\operatorname{Re}A\ge1/(28\ell^2)$. Thus constants $c_1,C_1>0$ work uniformly in $\operatorname{Re}A_{\rm app}\ge c_1\ell^{-2}$ and $\|A_{\rm app}\|\le C_1$. For $\tau=c_1\ell^{-2}/C_1^2$, direct expansion gives
$$
 (1-\tau A_{\rm app})^*(1-\tau A_{\rm app})\le1-c_1^2\ell^{-4}/C_1^2.
$$
In the finite inverse sum its tail is exactly $(1-\tau A_{\rm app})^{\lceil\ell^9\rceil}A_{\rm app}^{-1}$, with norm at most $C\ell^2e^{-c\ell^5}$. The separate inverse replacement costs $C\ell^4e^{-c\ell^5}$ by the resolvent identity. This argument uses strict accretivity and works for a nonnormal $A_{\rm app}$.

The residual approximation error is at most a polynomial in $\ell$ times $e^{-c\ell^5}$, by finite product expansion with the original bounded cell factors. Since $\log b\le C_{K_0}\ell^4$, at $h=\ell^{20}/b$ this is eventually smaller than $h/2$. Even without normality of $S_{\rm app}$, $\|1-S\|\le1$ yields $\|(1-h)(1-S_{\rm app})\|\le1-h/2$. The tail at $\lceil\ell^5/h\rceil$ costs $2h^{-1}e^{-\ell^5/2}$. Replacing the full perturbed inverse by $S_h^{-1}$ costs $2h^{-2}\|S_{\rm app}-S\|$. The inverse followed by its adjoint has order $S_h^{-1}S_h^{-*}=(S_h^*S_h)^{-1}$. All remaining products in $J$ have a fixed number of factors with polynomial bounds in $b$. Hence $\|J_{\rm loc}-Q_bJ\|\le C_k b^{-k}$ for every fixed $k$.

For each primitive cell matrix the endpoints and all links supplying an output lie within $C\ell$ of its site, including the plaquette collar. For a Wilson polynomial the analogous radius is its path bound. In a product, take an intermediate site in the kernel support of the left factor; all data used by the right factor are then within the sum of the two radii from the output. Adjoint reversal changes the bound by at most a factor two because an input is within the kernel radius from any contributing output. Thus the first inverse polynomial costs $C\ell^{14}$ in radius, and its use in the second inverse polynomial costs $C\ell^{19}/h$. The adjoints in the final fixed product preserve that order. The literal $Q_b$ paths stay in their terminal block. The radius beyond that block is therefore $Cb/\ell$; the number of polynomial paths does not affect the radius. Finite matrix operations give smoothness in the links, and real coefficients preserve gauge covariance and the adjoint antiunitary.

### Relative comparison at arbitrary small singular values

Set $\delta=Q_bJ-J_{\rm loc}$ and take the chirality-even part of $Q_b-J_{\rm loc}D$ to form $Y_{\rm loc}$. The original filtered $Y$ is chirality even, by $\operatorname{Re}A^{-1}$, the spin-independent factors and the residual circle. Then
$$
 Y_{\rm loc}-Y=LD,\qquad
 L=\tfrac12[\delta+\mathrm{chir}_{\rm term}\,\delta\,
                    \mathrm{chir}_{\rm fine}(2D-1)^*],
 \qquad \|L\|\le\|\delta\|.
$$
The two strictly local coefficient rows multiply $D$ and $D^*$ separately. The displayed single-$D$ factor is used only for this norm and for exact kernel saturation. The fine mass $Y_{\rm loc}^*Y_{\rm loc}/(bc)$ is positive, gauge covariant, charge compatible and of rank at most $r$, because the row intertwines both chirality and the adjoint antiunitary. The original bound $\|Y\|\le C\ell$ gives its norm below one for all sufficiently fine cutoffs.

For $0<m<1$, $D_m=m+(1-m)D$ is invertible and $K_m=D_m^{-1}-1$ is accretive since $\operatorname{Re}D_m-D_m^*D_m=m(1-m)(1-D^*D)$. For a circle eigenvalue $\lambda$ set $u=|\lambda|^2=\operatorname{Re}\lambda$. The identity $|1-\lambda|^2=1-u$ gives
$$
 |\lambda|^2\left|{1\over m+(1-m)\lambda}-1\right|^2
 ={u(1-m)^2(1-u)\over u+m^2(1-u)}\le1.
$$
Hence the two endpoint bounds $\|DK_m\|,\|K_mD^*\|\le1$ cost no inverse mass. The normalized terminal matrices for the two rows are $c1+b^{-1}Y K_mY^*$ and $c1+b^{-1}Y_{\rm loc}K_mY_{\rm loc}^*$. Each has least singular value at least $c$. Their difference in norm is at most $b^{-1}\|L\|(\|Y\|+\|Y_{\rm loc}\|)$ by expanding once at each end. Factoring their determinants in both orders and multiplying the absolute square roots by $p(D_m)$ before the limit proves the two-sided relative estimate for the undivided physical masses. This argument also gives both zero densities when a fine kernel vector is invisible to $Q_b$. After integration, the relative error between the two mass insertions is still bounded by $\exp(C_{k,r}b^{-k})$ in either direction, also when both integrals use the same $Z_0$. An absolute $C_{k,r}b^{-k}$ error in vacuum units would require control of the size of one normalized integral. The comparison with the original physical top additionally carries the printed $C_r(\ell^2/b+\ell^{-18})$ logarithmic cost.

For an exact replay I used both twelve-dimensional fine operators from [the rank-$r$ check](check_physical_chiral_mass.py), with $G=(3/4)1_{\rm spin}\otimes vv^T$, $v=(3/5,0,4/5)^T$ and $B=1+(1/4)1_{\rm spin}\otimes vv^T$. At $h=1/4$ SymPy rational matrix arithmetic verified $1-F_{\rm even}fH=JD$ on each, including the nullity-four operator. For the two rows in that check I perturbed $Q_bJ$ by $Q_b$ composed with the interchange of the two chiral spin blocks, divided by $1000$. The chirality-even row difference obeyed the displayed $LD$ identity exactly in all four cases. For the fine mass determinants with row Gram divided by five, both comparisons were positive on the invertible fixtures. On the detected four-zero-mode fixture the two determinants were exactly equal and positive; on the invisible fixture both were zero.

I accept the claimed smooth finite-range coefficients, exact kernel pairing and relative Pfaffian comparison at the stated physical scale.

Signed by OpenAI Codex, independent reviewer __source_review__.
