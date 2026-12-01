# The original four-dimensional Pfaffian on the large-curvature sites

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [64f7c8eb][input]. The [November massive-QCD shear, `push`][donor] retains arbitrary source insertions when the eliminated matrix is invertible. We use the [single-Majorana Berezin orientation](november_qcd_spectator_saturation.md) on adjoint links and the physical, time-antiperiodic seam. The earlier [box-mode lift][prior] gives a residual Pfaffian on a kinetic defect span. The calculation here uses an onsite tilt on the original fine lattice, keeps its complex phase, and bounds the size of the remaining matrix relative to the true signed partition at the fixed negative mass endpoint.

Take $V=N^4$, $3\mid N$, $N\ge36$, $\beta=4\log N$. Write the mass as $m=-d$ with $0<d_0\le d\le1/2592$, keeping $d_0$ fixed. With $D_m$ the original $12V$-dimensional Wilson matrix, $H=\gamma_5D_m$ is Hermitian. Its real eigenvalues in absolute value are the singular values of $D_m$. The [local Wilson-square estimate, (2)][square], with $W=\operatorname{Re}D_0$ and $V(x)$ its local curvature potential, reads
$$
 H^2\succeq d^2I+2(1-d)W-V(x),\qquad
 V(x)=1000\sum_{p:\,\mathrm{dist}(x,p)\le3}\|I-\operatorname{Ad}U_p\|.
$$
The sum is over original plaquettes and distance is to their nearest corner. Let $L$ be an absolute upper bound on the number of terms. For $q_p=\operatorname{tr}U_p/2$ the squared adjoint chord is at most $8(1-q_p)$. Thus $V(x)^2\le8\cdot10^6 L\sum_{p:\,\mathrm{dist}(x,p)\le3}(1-q_p)$. Use a smooth function of this last expression with values $0\le\zeta_x\le1$, zero for arguments at most $d_0^2/16$ and one from $d_0^2/4$ upwards. Let $S$ comprise the sites with $\zeta_x>0$. Let $J$ insert their full twelve components with weights $\zeta_x$, in the original order, and set $P=JJ^T$. This is scalar multiplication by $\zeta_x^2$, with
$$
 0\le P\le I,\qquad V(x)\le d_0/2+V_{\max}P,\qquad V_{\max}=2000L .
$$

## Uniformly invertible local matrix and the original low singular space

At each real $|z|\le d/2$ the matrix $H-zI+iP$ has smallest singular value at least $g=c d$, with $c=1/[4(10+V_{\max})]$. This holds on every field. Indeed for a unit vector $v$ put $s=\|(H-zI+iP)v\|$. Its imaginary quadratic form gives $\langle P\rangle_v\le s$ and $\|Pv\|^2\le s$. Taking the real part after multiplying by $\gamma_5$ gives $\langle W\rangle_v\ge d-|z|-s$, since $\gamma_5P$ is Hermitian. For $s\le1$,
$$
 \|Hv\|^2\le (|z|+s+\sqrt{s})^2\le2z^2+8s ,
 \quad
 (10+V_{\max})s\ge d^2+2(1-d)(d-|z|)-d_0/2-2z^2\ge d(1-d)/2 .
$$
The case $s>1$ also implies the stated bound. The same argument holds with $P$ replaced inside the imaginary tilt by any scalar multiplication $P\le M\le I$: $\|Mv\|^2\le\langle M\rangle_v\le s$, and the real-part calculation is unchanged. The order in $d$ is attained on flat fields as $N\to\infty$ at $z=0$, since there $P=0$ and the flat least singular value tends to $d$.

For sets of sites separated by graph distance $R$, the inverse of $H-zI+iP$ between them has norm at most $2g^{-1} e^{-\alpha R}$ for $\alpha=\log(1+g/32)$. Conjugation by multiplication by $e^{\alpha\,\mathrm{dist}(x,S')}$ for a nonempty set $S'$ changes the matrix by at most $8(e^\alpha-1)\le g/4$, by its eight original nearest-neighbor hops. The seam signs are unitary. The inverse in the changed norm is at most $4/(3g)$.

In particular the entire low eigenspace of the *unmodified* $H$, including superpositions, has exponentially small norm away from $S$. Partition $[-d/2,d/2]$ into at most $2+2d/g$ disjoint intervals of radius at most $g/4$. For an interval with center $z$ let $Y$ embed its spectral subspace, and let $H_I$ be the restriction there. The exact relation
$$
 (H-zI+iP)Y-Y(H_I-zI)=iP Y
$$
remains valid after weighting on the left, leaving the right-hand source unchanged since $P$ is supported on $S$. Solve for the weighted $Y$ by a convergent geometric series using $\|H_I-zI\|\le g/4$ and the weighted inverse bound. Its norm is at most $2/g$. Orthogonality in the input intervals and Cauchy–Schwarz give
$$
 \|\mathbf1_{\mathrm{dist}(x,S)\ge R}\,\mathbf1_{[-d/2,d/2]}(H)\|
   \le\frac{2\sqrt{2+2d/g}}{g}\,e^{-\alpha R}.                         \tag{1}
$$
When $S$ is empty the subspace is zero by the uniform bound for all $z$. This gives (1) for the right singular space; local conjugation by $\gamma_5$ gives the same result on the left. Its dimension is at most $12|S|$: a nonzero vector in that space vanishing on $S$ would have $\|Hv\|\le d/2$ and $\langle W\rangle_v\ge d/2$ when normalized. The square lower bound then gives $\|Hv\|^2\ge d-d_0/2>d^2/4$. The number of Majorana singular pairs below or at $d/2$ is at most $6|S|$.

## One bordered Pfaffian, including its phase and all source degrees

Write $C$ for the packet's sitewise unitary charge matrix, $A=CD_m$ and $A_*=C\gamma_5(H+iP)$. Since $(C\gamma_5)^T=-C\gamma_5$ and $P$ is scalar in spin and color, $A_*$ is skew. Its inverse has the norm and locality bounds above. On the active sites put $B=iC\gamma_5$ on every full spin-color block. Thus $A=A_*-JBJ^T$. For the $2k$ source rows in the ordered matrix $R$ the exact native coefficient is
$$
 \frac{\operatorname{Pf}\begin{pmatrix} A&R^T\\-R&0\end{pmatrix}}
      {\operatorname{Pf}C}
 =
 \frac{\operatorname{Pf}A_*}
      {\operatorname{Pf}C\,\operatorname{Pf}(-B^{-1})}
 \operatorname{Pf}\begin{pmatrix}
 -B^{-1}+J^T A_*^{-1}J & J^T A_*^{-1}R^T\\
 R A_*^{-1}J           & R A_*^{-1}R^T
 \end{pmatrix}.                                                        \tag{2}
$$
Apply Pfaffian block shears of determinant one to the enlarged matrix in order physical, active, sources, with upper off-diagonal blocks $J,R^T$, active diagonal $-B^{-1}$ and other new entries zero up to skew transpose. Integrating the active block first gives the left border multiplied by $\operatorname{Pf}(-B^{-1})$. Integrating the physical block first gives the right side. Moving the even-dimensional active block past the sources costs no sign. The physical dimension is a multiple of four; the left border is exactly the coefficient of the packet density $e^{-\lambda^T A\lambda/2}$ with its ordered $2k$ insertions. This also follows on invertible $A$ by contracting the rows with $A^{-1}$ and then by polynomial continuity. Empty blocks have Pfaffian one. The residual matrix has dimension $12|S|+2k$. Neither its inverse nor the inverse of the original $D_m$ is used at a zero. Equation (2) applies separately to each complete clover row, its temporal translates, and the two independent histories of a determinant.

For clarity, the regular complex prefactor has a local logarithm with specified phase. At $iC\gamma_5$ its Pfaffian divided by $\operatorname{Pf} C$ equals one: the two orthogonal chiral subspaces for the $C$ bilinear form have dimension $6V$ each and factors $i^{3V}$ and $(-i)^{3V}$ in the ratio. Continue first along $uH+iI$, then along $H+i[I-u(I-P)]$, $0\le u\le1$, with left multiplier $C\gamma_5$ at every point. The first path has gap at least one by Hermiticity; the second has the gap just proved. Consequently the ratio $\operatorname{Pf}(A_*)/\operatorname{Pf}C$ is the exponential of
$$
 \frac12\int_0^1\!\operatorname{Tr}[(uH+iI)^{-1}H]\,du
 -\frac{i}{2}\int_0^1\!\operatorname{Tr}[(H+i(I-u(I-P)))^{-1}(I-P)]\,du .       \tag{3}
$$
This follows by the logarithmic derivative of an invertible skew Pfaffian, fixing the initial value. For either matrix $G$ in the inverses in (3), take a common $M\ge\|G\|$, for example 12. The sum of $(I-G^*G/M^2)^jG^*/M^2$ for $0\le j<n$ approximates $G^{-1}$ within $g^{-1}(1-g^2/M^2)^n$. Each term has range at most $2j+1$ in the untouched lattice, apart from the fixed neighborhood defining the diagonal mask. The per-site logarithm is thus a sum of finite-range gauge-invariant diagonal trace terms with uniform exponentially decreasing truncation error at fixed $d_0$. Equation (3) retains a complex phase. Only the complete product in (2) gives the original Pfaffian orientation.

## Size of the residual on the true signed-source scale

Take $r=d_0/2$, and let $H_r(U)=\prod_{j}\max(r,\sigma_j)$, with one singular value $\sigma_j$ per skew pair of $A$. It bounds the supremum of the absolute degree-$2k$ undivided, oriented source readings on orthonormal rows multiplied by $r^k$, simultaneously over $k$ and field-dependent frames. Arbitrary rows cost their exterior Gram volume. Let $E$ be the sum of the fundamental Wilson defects, and write $Z_m$ for the original signed partition with the orientation above. There exist constants $K_{d_0},c_{d_0}>0$ such that uniformly throughout the stated mass interval for sufficiently large admitted $N$,
$$
 \frac{1}{Z_m}\int e^{-\beta E} H_r(U)
      \mathbf1_{\{|S|>K_{d_0} V\beta^{-6/5}\}}\,dU
          \le \exp[-c_{d_0}V\beta^{-1/5}].                              \tag{4}
$$
In the [singular-value comparison](endpoint_pfaffian_pressure.md) all flat singular values exceed $r$ because their squared symbol is at least $d^2$. Clipping the logarithm at this fixed $r$ and choosing box side $\lfloor\beta^{1/4}\rfloor$ bounds $\log H_r-\log[\operatorname{Pf}(A(I))/\operatorname{Pf}C]$, by $C_{d_0}\beta^{-1/4}(V+\beta E)$. The same pinned proof gives the signed lower pressure within $C V(\beta^{-1/5}+1/N)$ of the log flat Pfaffian plus the pure log partition. Absorb the energy term by pure stiffness $b=\beta-C_{d_0}\beta^{3/4}\ge\beta/2$. The pure mean-energy bound on that interval costs $C_{d_0}V\beta^{-1/4}$ in the log partition comparison, as in [the physical spatial resolvent proof](physical_spatial_resolvent.md). Thus the cost relative to pure probability at $b$ is at most $e^{C_{d_0} V\beta^{-1/5}}$.

Each active site forces a nearby face with $1-q_p>\rho=d_0^2/(128\cdot10^6 L^2)$ and each face can serve at most a fixed number $L'$ of sites. Of any family of faces at least half are incident to some one of the four directions. In the pure gauge theory choose that direction as time. For any prescribed $h$ such faces the [temporal kernel estimate, (4)][tilt] bounds their joint exponential moment with coefficient $b/2$ by $2^{3h/2}$. All other stiffnesses and the torus period are unchanged. Exponential Markov and a union over sets give a probability at most $4\binom{3V}{h}(2^{3/2}e^{-b\rho/2})^h$, taking $h=\lfloor K_{d_0}V\beta^{-6/5}/(2L')\rfloor$ for the event in (4). The entropy per chosen face is $O_{d_0}(\log\beta)$, while $b\rho/2\ge\beta\rho/4$. Taking $K_{d_0}$ large absorbs the signed pressure cost and proves (4). Earlier [shrinking-mass curvature-cluster bounds][clusters] and [vanishing-sea source estimates][rough] have different mass domains.

In particular the exceptional contribution after two independent integrations, each with its own fixed number of bounded source rows, is also exponentially small in absolute signed-vacuum units with both original weights. The other copy contributes its full clipped mass. The preceding pressure comparison bounds that mass by $e^{C_{d_0}V\beta^{-1/5}} Z_m$. Increasing $K_{d_0}$ once more in (4) pays this factor and any fixed inverse-power source normalization. Thus the original B08 numerator at its fixed negative endpoint reduces, up to this absolute error, to two independent integrations of the bordered matrices (2) on the stated sparse sets. The relative error against the Ward determinant itself and the sign of this reduced integral remain open.

The [exact replay](check_sparse_wilson_majorana_endpoint.py) compares the native Grassmann blade with both borders in 56 rational complex source calculations. It includes a saturated zero pair, both nonzero vacuum signs, nonprojective site weights and repeated rows. Distinct OpenAI Codex AI reviews by `scope_review` and `transfer_review` covered the uniform gap, rank, source orientation and the cost of two independent histories.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/64f7c8ebf2767b89a053b97d616b44dd196a212e
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[square]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/wilson_curvature_singular_rank.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64f7c8ebf2767b89a053b97d616b44dd196a212e/n1/research/stage45_wilson_defect_modes_20261128/defect_island_elimination.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[clusters]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_curvature_clusters.md
[rough]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/arbitrary_sea_rough_low_modes.md
