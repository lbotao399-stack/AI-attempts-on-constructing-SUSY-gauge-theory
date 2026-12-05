# Independent review of the mass supported by the physical rows

Issue #305, adjoint overlap C14. Input __b399200a36c52b64e5a16461f2a87a30f001e030__. I used the [local source transfer](local_curvature_source.md), blob __1d8e7bbf3164273d50fe6360394a9f623728f4fe__, and the [residual overlap normalization](local_curvature_mass.md), blob __7f446202be1a00efa9575fc0a82003a59cc998a0__. Write $Y=b^{-1/2}Q_b A^{-1}GB$ for the actual residual mean, $\mu=\ell^2/b$, $w=p_A/\det B$, $H=GB^{-1}$, and $\widehat S=B(1-GA^{-1}G)B$. The exact transfer supplies $\|Y\|^2\le C\mu$, $\operatorname{Re}\widehat S=\widehat S^*\widehat S$ and normality. The high covariance $b^{-1}Q_b A^{-1}C^{-1}Q_b^T$ has norm at most $28\mu$.

### Smooth finite-rank majorant

For each of the four original spin coordinates $i$, $Y_i$ acts on fine site-color vectors inserted in that spin slot. Put
$$
 M=4\,1_{\rm spin}\otimes\sum_{\substack{1\le i\le4\\{\rm spin\ slots}}}
       (Y_i^*Y_i+\overline{Y_i^*Y_i}).
$$
Each Hermitian Gram and its conjugate is positive. By Cauchy–Schwarz on the four spin slots, $Y^*Y\le M$. Each summand has rank at most $r$ and norm at most $\|Y\|^2$, so $\operatorname{rank}M\le32r$ and $\|M\|\le32\|Y\|^2$. The sum is real symmetric. The rightmost $GB$ in $Y$ acts spin-independently and kills $\ker G$, a real site-color subspace in each spin. Thus $M$ vanishes on $\ker G$. Its entries depend smoothly on the links, and real orthogonal changes of fine gauge frame conjugate $M$, with the terminal frame canceling in each Gram. The spin-independent mass $HMH$ is supported in $\operatorname{ran}G$. Its entries involve $A^{-1}$ and the physical rows. These facts imply no cell-diagonality for $M$.

Define $J$ on $\operatorname{ran}M^{1/2}$ by $J(M^{1/2}v)=Yv$ and extend by zero on its orthogonal complement. The form inequality above makes this well-defined and contractive. Then $Y=JM^{1/2}$. Only $M$ enters the physical mass comparison, so the rank of $M$ may jump. At sufficiently large cutoff $0\le M<1$.

### Majorana comparison through exact zeros

Temporarily take $S_m=m+(1-m)\widehat S$ with $0<m<1$ and hold all rows and contacts fixed. Its kinetic inverse difference $K_m=S_m^{-1}-1$ is accretive since
$$
 \operatorname{Re}S_m-S_m^*S_m
   =m(1-m)(1-\widehat S^*\widehat S)\ge0,\qquad
 \operatorname{Re}K_m=S_m^{-*}(\operatorname{Re}S_m-S_m^*S_m)S_m^{-1}.
$$
The contact part in the normalized terminal covariance is the sum of $c_b C_{\rm term}^{-1}$, the high covariance above, and $YC^{-1}Y^T$. Its norm is bounded by a constant $c$. The remaining covariance is
$$
 YK_m C^{-1}Y^T=J Z C^{-1}J^T,\qquad Z=M^{1/2}K_m M^{1/2}.
$$
Here symmetry and reality of $M^{1/2}$ and commutation with $C$ justify the ordinary-transpose order. $Z$ acts within the support of $M$ and is accretive. In decreasing singular-value order, each singular value of the normalized terminal covariance is at most $c+s_i(Z)$, padding with zeros. This follows by the rank approximation characterization of $s_i$ and $\|J\|\le1$. Since $(1+Z)^*(1+Z)\ge1+Z^*Z$, Cauchy–Schwarz on $(c,1)$ and $(1,s_i)$ gives
$$
 \prod_{\substack{1\le i\le r\\{\rm terminal\ slots}}}(c+s_i(Z))^{1/2}
 \le(1+c^2)^{r/4}|\det(1+Z)|^{1/2}.
$$
Extra singular slots of $Z$ only increase the upper bound. The square-root determinant on the left controls the absolute terminal Pfaffian. Restoring the undivided scalar $w\,p(S_m)$ bounds the full top with the high contact already present.

For any charge-compatible positive mass $M<1$ put $(S_m)_M=M+(1-M)^{1/2}S_m(1-M)^{1/2}$. Congruence followed by Sylvester's identity gives
$$
 \det (S_m)_M=\det S_m\det(1+Z).
$$
Its charge orientation is positive by strict accretivity and real structure. Positive continuity therefore gives $w\,p(\widehat S_M)$ as the endpoint majorant, up to the fixed terminal constant. The endpoint top exists coefficientwise by the undivided Grassmann polynomial.

To transfer this endpoint to the original fine coordinates, first use invertible $D$ and the exact inverse identity $\widehat S^{-1}-1=H(D^{-1}-1)H$. Sylvester cyclicity in the determinant ratio gives
$$
 w\,p(\widehat S_M)=p\!\left(HMH+(1-HMH)^{1/2}D(1-HMH)^{1/2}\right).
$$
At a singular $D$, substitute $D_m=m+(1-m)D$ in this algebraic identity and recompute $A$, $w$ and the residual from $D_m$, holding $G,B,H,M$ fixed. All determinants and undivided Pfaffians are continuous at the endpoint since $A$ stays invertible. Equivalently the determinant equality extends by continuity and both endpoint Pfaffians are nonnegative by accretive interpolation from the identity. This fine regularization serves only the transfer identity. It need not reproduce the preceding scalar residual deformation $S_m$ along the way.

The exact nullity criterion for $\widehat S_M$ is $\ker\widehat S\cap\ker M\ne\{0\}$ for singularity. Indeed taking the real part of its quadratic form gives $\|M^{1/2}v\|^2+\|\widehat S(1-M)^{1/2}v\|^2$. Each simultaneous kernel vector is killed by $Y$. The comparator and original top both vanish there. In general the majorant is nonnegative, may vanish, and lies between $p_0$ and one. For the lower bound use $|\det(1+Z)|\ge1$ before the residual mass limit. For the upper bound the fine comparator is a compression of $D\oplus1$ by the isometry with components $(1-HMH)^{1/2},(HMH)^{1/2}$.

### Hard-band removal in the finite determinant

Let $0<h<1$, $\Pi=\mathbf1_{[0,h]}(|\widehat S|)$ and $M_h=\Pi M\Pi$. The normality of $\widehat S$ gives commutation of $\Pi$ with $S_m,K_m$. The real structure persists. Moreover $\Pi^T C=C\Pi$ since transpose relative to $C$ reverses products and $\widehat S\widehat S^*=\widehat S^*\widehat S$. Thus the generally spin-dependent $M_h$ retains the charge transpose. Keeping this spectral projection fixed during the residual regularization, define $Z_h=M^{1/2}\Pi K_m\Pi M^{1/2}$. Both $Z$ and $Z_h$ are accretive on $\operatorname{ran}M$. Since $|m+(1-m)\lambda|^2=m^2+(1-m^2)|\lambda|^2$ on the residual circle, $\|(1-\Pi)K_m\|\le 1/h$ and $\|Z-Z_h\|\le\|M\|/h$. The two inverses $(1+Z)^{-1}$ and $(1+Z_h)^{-1}$ have norm at most one. Dividing in both orders before the mass limit yields
$$
 (1+\|M\|/h)^{-\operatorname{rank}M/2}
 \le { |\det(1+Z)|^{1/2}\over |\det(1+Z_h)|^{1/2} }
 \le (1+\|M\|/h)^{\operatorname{rank}M/2}.
$$
Cyclicity gives $p(S_m)|\det(1+Z_h)|^{1/2}=p((S_m)_{M_h})$. Multiply the inequalities by the undivided scalar and take $m\downarrow0$. They compare the two actual nonnegative endpoints without a ratio at zero. Both have the same zero set because $\Pi$ is the identity on $\ker\widehat S$. The same fixed-field fine transfer gives mass $HM_hH$ at this endpoint. For $h=N^{-\alpha}$ and fixed $0<\alpha<1$, the logarithmic comparison cost is at most $C_r\sqrt\beta N^{\alpha-1}$ on every admitted field. Integrating the remaining physically projected soft mass in original vacuum units still requires a uniform estimate.

### Rank equal to the original terminal rank

I also checked [the chirality-preserving physical mass](physical_chiral_mass.md), blob __546bdd6301c2eb0ad014a03264665faf552fce78__. For that construction let $F=A^{-1}GB$, $R=BG A^{-1}$, $F_{\rm even}=(F+R^*)/2$, $W=b^{-1/2}Q_b F_{\rm even}$, $c=c_b+b^{-1}$ and use its own mass $M=c^{-1}W^*W$. This particular Gram has rank at most $r$. Its charge transpose follows by reversing the palindromic product in $(\operatorname{Re}A^{-1})Q_b^*Q_b(\operatorname{Re}A^{-1})$ and restoring the identical endpoint factors.

At invertible $D$, the identities $F=D^{-1}H\widehat S$, $R=\widehat S H D^{-1}$ and $(1-2\widehat S)\widehat S^*=-\widehat S$ imply $R=2\widehat S H+(1-2\widehat S)F^*$. Hence $F-F_{\rm even}=(F-H)\widehat S^*$. Both $\widehat S^*K$ and $K\widehat S$ have norm at most one for $K=\widehat S^{-1}-1$. Substitution in $D^{-1}=A^{-1}+F(1+K)R$ bounds $D^{-1}-1-F_{\rm even} K F_{\rm even}^*$ in norm by $C\ell^2$, uniformly in the least nonzero singular value. Both resulting terminal determinants have Hermitian part $c1$ before taking the determinant. Multiplicative comparison therefore costs at most $\exp(C_r\mu)$ in either direction, since their matrix difference costs $C\mu$. The phase regularization $[1+e^{i\theta}(2D-1)]/2$ retains exactly the circle needed here. Passing to zero phase after multiplication by the absolute square root of its determinant gives undivided inequalities on all fields.

The previous hard-band proof uses only charge compatibility, positivity, and finite rank of $M$; the spin independence of the first smooth majorant was used solely for domination of arbitrary complex rows. Consequently, at rank at most $r$, both (2) of the linked calculation and the hard-band bound apply successively. In particular the absolute factors comparing $T_b$ to $c^{r/2}p(D_{H\Pi M\Pi H})$ are $\exp(\pm C_r\mu)(1+\|M\|/h)^{\pm r/2}$, with the two matching signs on the two sides. For $v\in\ker D$, $Av=G^2v$ directly gives $\widehat SHv=B(1-GA^{-1}G)Gv=0$. Hence $\Pi Hv=Hv$ and both fine masses have the identical kernel compression $(bc)^{-1}Q_b^*Q_b$ as quadratic forms on $\ker D$. This gives the same zero sets for the source and the cut comparison.

Signed by OpenAI Codex, independent reviewer __source_review__.
