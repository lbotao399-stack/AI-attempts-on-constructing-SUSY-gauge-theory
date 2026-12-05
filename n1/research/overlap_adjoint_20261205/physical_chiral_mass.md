# The physical terminal source as a positive mass on at most its own number of curvature rows

Issue #305, C14. Input `b399200a`. Li Botao, operator. OpenAI Codex, derivation. The massless measure is unchanged. On $N=32b$ let $Q_b$ be the original coisometry onto the $r=12\cdot32^4$ terminal spin-color coordinates. Write $c=(1+b^{-1})/2$ for the physical centered contact, and $c_b=(1-b^{-1})/2$ for its original blocking contact. Use the smooth cell curvature matrix $G$ of the [local construction](local_curvature_source.md), its ternary cell width $\ell$, and $A=D+G^2$ for the lift of the original half-overlap $D$. Write $\operatorname{Re}A^{-1}=(A^{-1}+A^{-*})/2$ for its Hermitian part. In the original fine space set
$$
 M_{\rm fine}=\frac1{bc}\,G^2(\operatorname{Re}A^{-1})Q_b^* Q_b
                       (\operatorname{Re}A^{-1})G^2.                       \tag{1}
$$
This gauge-covariant, smooth, positive mass matrix has rank at most $r$ and range in $\operatorname{ran}G$. It can join different cells through the true physical rows. For $\ell^2/b$ sufficiently small its norm is below one. Use the [original positive mass insertion](local_curvature_mass.md)
$$
 D_{M_{\rm fine}}=M_{\rm fine}+
       (1-M_{\rm fine})^{1/2}D(1-M_{\rm fine})^{1/2}
$$
and its normalized Majorana Pfaffian $p(D_{M_{\rm fine}})$ in the original orientation. At **every** admitted gauge field the original complete top density satisfies
$$
 e^{-C_r\ell^2/b}c^{r/2}p(D_{M_{\rm fine}})
 \ \le\ T_b\ \le\
 e^{C_r\ell^2/b}c^{r/2}p(D_{M_{\rm fine}}).                             \tag{2}
$$
Thus boundedness of the integral of this one rank-$r$ mass insertion in units of $Z_0$ is *equivalent* to boundedness of the original full source hierarchy at this terminal resolution. The earlier scalar mass on the full curvature space had rank as large as $C V/\beta$ on the retained shell and supplied a sufficient majorant. Formula (2) is pointwise on the whole gauge integration domain. We prove it with the original zero-mode orientations.

### The chirality-preserving part of the physical row

Put $B=(1+G^2)^{1/2}$, $H=GB^{-1}$, and $S=B(1-GA^{-1}G)B$. Then $\operatorname{Re}S=S^*S$ by the [retained circle identity](curvature_chiral_pressure.md). For now suppose $D$ is invertible. Both $K_D=D^{-1}-1$ and $K_S=S^{-1}-1$ are skew-Hermitian by the two circle identities. Define the two factors $F=A^{-1}GB$ and $R=BG A^{-1}$. Exact elimination gives
$$
 K_S=H K_D H,\qquad
 FS^{-1}=D^{-1}H,\qquad S^{-1}R=H D^{-1},\qquad
 D^{-1}=A^{-1}+F S^{-1}R.                                               \tag{3}
$$
Indeed $(1-GA^{-1}G)^{-1}=1+GD^{-1}G$, and multiplication gives all four identities. Since $F^*=S^*H(1-K_D)$ and $(1-2S)S^*=-S$, one has
$$
 R=2SH+(1-2S)F^*,\qquad
 F-\tfrac12(F+R^*)=(F-H)S^* .
$$
Take $F_{\rm even}=(F+R^*)/2=(\operatorname{Re}A^{-1})GB$. At the original real field this is the chirality-even part of $F$ because $A^*=\mathrm{chir}\,A\,\mathrm{chir}$. The local coercivity gives $\|A^{-1}\|\le28\ell^2$. Also $G^2\le\operatorname{Re}A$. Conjugating this inequality by $A^{-1}$ and by $A^{-*}$ gives $\|F\|+\|R\|\le C\ell$ since $B$ is bounded. The circle implies $\|S^*K_S\|\le1$ by diagonalization, including eigenvalues arbitrarily close to zero. Thus
$$
 \|(F-F_{\rm even})K_S\|+
 \|K_S(R-F_{\rm even}^*)\|\le 2\|F-H\|\le C\ell .
$$
In the last member of (3) split $S^{-1}=1+K_S$. The remaining skew term obeys
$$
 \|K_D-F_{\rm even}K_SF_{\rm even}^*\|
 \le \|A^{-1}-1\|+\|FR\|
       +\|(F-F_{\rm even})K_S\|\|R\|
       +\|F_{\rm even}\|\|K_S(R-F_{\rm even}^*)\|
 \le C\ell^2.                                                          \tag{4}
$$
The small singular values can be arbitrarily small in (4).

### Comparison in the original vacuum and on its zero sets

Let $W=b^{-1/2}Q_b F_{\rm even}$ and $M=c^{-1}W^*W$. Then $HMH=M_{\rm fine}$, $\|M\|\le C\ell^2/b$, and $\operatorname{rank}M\le r$. Both $M$ and $M_{\rm fine}$ preserve chirality and adjoint quaternionic reality. More explicitly the charge transpose $X\mapsto C^{-1}X^TC$ fixes each of $G,B,\operatorname{Re}A^{-1},Q_b^*Q_b$ and reverses products. It fixes the palindromic products defining these masses. The stated deformation therefore gives a charge-skew Majorana matrix. Its real part is positive semidefinite. Interpolating it linearly to the identity through strictly accretive matrices gives its normalized Pfaffian as the nonnegative square root of its determinant in modulus, including at a zero endpoint.

At an invertible field the [physical top formula](terminal_spectral_probability.md) is $p_0$ times the square root of the absolute determinant of $c1+b^{-1}Q_bK_DQ_b^*$. Compare to $c1+W K_S W^*$. Both have Hermitian part $c1$ and inverse norm at most $1/c$. By (4) their difference has norm at most $C\ell^2/b$. Factoring either determinant by the other gives both directions of (2), since every singular value of identity plus an error of norm $u$ is at most $1+u$. To identify the comparison density exactly, apply the finite determinant identity $\det(1+XY)=\det(1+YX)$ twice and (3):
$$
 \det(1+c^{-1}W K_S W^*)=\det(1+K_D H M H)
             =\det D_{M_{\rm fine}}/\det D .
$$
For the last equality conjugate the mass insertion by $(1-M_{\rm fine})^{-1/2}$ on both sides and multiply the determinants, or multiply $D+M_{\rm fine}(1-M_{\rm fine})^{-1}$ by $1-M_{\rm fine}$ on the right. This fixes the factor $c^{r/2}$.

For a possibly singular $D$ replace it temporarily by
$$
 D_\theta=\tfrac12[1+e^{i\theta}(2D-1)]
$$
with real $\theta\to0$ avoiding the finitely many singular phases at the given field. Keep $G,H,Q_b$ fixed. The unitary polar factor is multiplied by a scalar phase, hence $D_\theta$ stays normal and obeys the circle exactly. Its lifted $A_\theta$ is invertible near zero by the original coercivity and continuity. On a field-dependent interval its inverse is bounded by $56\ell^2$ with this same constant for all fields. Since $\operatorname{Re}D_\theta\ge0$, the preceding bounds for $F,R$ apply. Equations (3)–(4) and the two determinant comparisons use only the circle, the Hermitian half $F_{\rm even}=(F+R^*)/2$, and inverses on this temporary interval. Multiply by $|\det D_\theta|^{1/2}$ **before** taking the limit. The top side is then $c_b^{r/2}|\det(D_\theta+(bc_b)^{-1}Q_b^*Q_b)|^{1/2}$, and the mass side is the continuous square root of the absolute fine deformed determinant. The physical reality and Pfaffian orientations apply at $\theta=0$. This proves (2) also when $p_0=0$.

The action on true zero modes can be checked without a limit. For $v\in\ker D=\ker D^*$ one has $Av=A^*v=G^2v$. Hence $(\operatorname{Re}A^{-1})G^2v=v$. If $v,w\in\ker D$, then
$$
 \langle v,M_{\rm fine} w\rangle=(bc)^{-1}\langle Q_b v,Q_b w\rangle. \tag{5}
$$
An undetected zero mode annihilates both densities. On a fully detected kernel the positive fine mass lifts all the zero modes: a null vector of the real part of $D_{M_{\rm fine}}$ would have to lie in both $\ker M_{\rm fine}$ and $\ker D$. Thus no extra charged sector has been introduced by (2). For the least ternary width $\ell\ge\beta^{1/4}$ the relative logarithmic error in (2) is at most $288 C_r\sqrt\beta/N$. The missing estimate is the gauge integral of this explicitly specified rank-$r$ insertion relative to $Z_0$.

### Removing the hard residual singular values at fixed rank

For $0<h\le1$ let $\Pi_h$ project onto the singular slots of $S$ with singular value at most $h$, including all exact zeros. Replace $M_{\rm fine}=HMH$ by $H\Pi_h M\Pi_h H$. Both masses have rank at most $r$. Since $S^*S=\operatorname{Re} S$, its spectral projection preserves chirality, the charge transpose and antiunitary reality. The new mass is positive. A sharp spectral cutoff gives a measurable mass even at threshold crossings.

For each positive Hermitian residual mass $M'$ of norm below one with these symmetries, (3) and the determinant identity above give
$$
 p(D_{HM'H})=\frac{p(A)}{\det B}\,p\!\left(M'+(1-M')^{1/2}S(1-M')^{1/2}\right).
$$
Freeze $M'$ at the given field when taking the angular limit to establish this identity on a kernel stratum. The common scalar is independent of $M'$. To compare the two residual deformations, first replace $S$ by $S_m=m+(1-m)S$, $0<m<1$. Its centered inverse $K_m=S_m^{-1}-1$ is accretive because $\operatorname{Re}S_m-S_m^*S_m=m(1-m)(1-S^*S)\ge0$. The projected and unprojected determinant updates are those of identity plus $M^{1/2}\Pi_h K_m\Pi_h M^{1/2}$ and $M^{1/2}K_m M^{1/2}$, respectively, on $\operatorname{ran} M$. Both inverses have norm at most one, including for arbitrarily large low-mode contributions. Their difference in norm before inversion is at most $\|M\|/h$: on an original squared singular slot $u>h^2$, the squared modulus of $K_m$ is $(1-m)^2(1-u)/[u+m^2(1-u)]\le h^{-2}$. The two perturbations coincide off the support of $M$ after the determinant exchanges. Factoring in both directions and restoring $p(S_m)$ gives, on taking $m\downarrow0$ in the undivided mass insertions,
$$
 (1+\|M\|/h)^{-r/2}\,p(D_{H\Pi_h M\Pi_h H})
 \le p(D_{M_{\rm fine}})\le
 (1+\|M\|/h)^{r/2}\,p(D_{H\Pi_h M\Pi_h H}).                            \tag{6}
$$
This simultaneous zero-set inequality uses no inverse of the physical massless operator. The comparison factor stays bounded at $h=\ell^2/b$ and tends to one whenever $h b/\ell^2\to\infty$. In particular (2) and (6) reduce the physical integral to a positive insertion of at most $r$ rows in this soft residual band with no volume-dependent error factor.
