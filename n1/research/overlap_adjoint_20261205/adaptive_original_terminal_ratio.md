# Exact physical terminal sources on the smaller row space

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. At physical terminal width $B=N/32$, with rank $r=12\cdot32^4$, use the intermediate width $b<B$ and the rows $F$ from the [adaptive reduction](adaptive_compensated_reduction.md). Its positive scalar is $P_0=\operatorname{Pf}(CA)$, where $A=D+F^*F$. On the original and additional row space keep the massless Schur matrix
$$
 S=1-FA^{-1}F^* .
$$
The complete original terminal functional, including its vacuum denominator and every source coefficient, admits a representation over this row space. For every fixed $\epsilon>0$, its dimension on the retained fields is at most $\epsilon V/\sqrt\beta$; omitting the other fields costs $e^{-c_\epsilon V}$ in the original vacuum units. Here $V=N^4$ and the widths, original gauge integration and running trajectory are as in the adaptive reduction.

## Terminal determinant and all original source rows

The actual composed block obeys $Q_B=RQ_b$ for the remaining transported coisometric mean $R$, with its original gauge history. Extend $R$ by zero on the additional rows of $F$, writing the extended map as $R_0$. Then $R_0 F=\sqrt{t_b}Q_B$. Its row projection is $P=R_0^*R_0$, of rank $r$. Set $\theta=t_B/t_b=(b-1)/(B-1)$. By the matrix determinant lemma on $A$,
$$
 \begin{aligned}
 p_0 &= P_0 |\det S|^{1/2},\\
 T_B &= c_B^{r/2}P_0
        |\det[S+\theta P(1-S)]|^{1/2}.
 \end{aligned}                                                          \tag{1}
$$
Indeed $D+t_B Q_B^*Q_B=A-F^*(1-\theta P)F$. By Sylvester's determinant identity the second determinant equals that of $1-H^2+HSH$ for $H=(1-\theta P)^{1/2}$. The latter is the compression of $S\oplus1$ by the isometry $y\mapsto(Hy,(1-H^2)^{1/2}y)$, and $S$ is a contraction by the [adaptive deletion proof](adaptive_physical_block_lift.md). Its determinant is also $(1-\theta)^r\det[S+\theta P/(1-\theta)]$, by left multiplication by $1-\theta P$. These identities allow exact massless zeros throughout.

For the full polynomial set $h=B/b$, with the original remaining noise coefficient $c_h=(1-h^{-1})/2$. Denote the row Grassmann variable by $z$: its first $r_b=12V/b^4$ coordinates equal $c_b^{-1/2}\chi_b$, and its other coordinates are the auxiliary variables of the adaptive lift, with charge form $C_y$. Write $C_z$ for the full row charge form. Apply the original remaining kernel to the intermediate polynomial and integrate all intermediate fermions. Since $d\chi_b=c_b^{-r_b/2}dz_{\rm original\ rows}$ cancels the intermediate scalar factor, the result at each fixed fine gauge field is
$$
 \frac{P_0 c_h^{r/2}}{\operatorname{Pf}(C_y)}
 \int dz\,
 \exp\!\left[
 \tfrac12 z^T C_z S z+
 \frac1{2c_h}
  (\chi_B-\sqrt{c_b/h}\, R_0z)^T C
  (\chi_B-\sqrt{c_b/h}\, R_0z)\right].                                \tag{2}
$$
The ordering of the full site blocks gives even permutation signs. In particular the possibly negative auxiliary orientation factor is retained. Reading the constant coefficient of (2) gives (1), since $c_h=c_B(1-\theta)$ and $c_b/(h c_h)=\theta/(1-\theta)$. Integrating all final rows gives the ordinary fine vacuum. Formula (2) retains the original massless terminal mean, contacts and every ordered source word and needs no inverse of $S$. It can be multiplied by gauge spectators before integrating.

## The massless reduced circle and exact zero modes

Put $X=A^{-1}F^*$. Then $F X=1-S$ and $D X=F^*S$. The overlap circle $\operatorname{Re}D=D^*D$ gives
$$
 \operatorname{Re}(1-S)=X^*(\operatorname{Re} A)X
 =(1-S)^*(1-S)+S^*FF^*S,\qquad
 \operatorname{Re}S=S^*(1+FF^*)S .                                      \tag{3}
$$
In particular $\ker S=\ker S^*$: a zero of $S$ is annihilated by $\operatorname{Re}S$ and then by $S^*$, and both nullities agree. The map $v\mapsto Fv$ sends $\ker D$ bijectively to $\ker S$, with inverse $y\mapsto Xy$. Indeed $XFv=v$ on $\ker D$, and $S y=0$ implies $FXy=y$ and $DXy=0$. Since $F$ is spin trivial, the two chiral multiplicities, including their difference, are preserved separately. The inverse estimates of the adaptive lift imply, on fine zero modes,
$$
 (28b^2)^{-1}\|v\|^2\le \|Fv\|^2
 \le (t_b+1/7)\|v\|^2 .
$$
The physical mass family gives $S_s=1-F[D_s+F^*F]^{-1}F^*$. For fine zero modes $v,w$,
$$
 \langle Fw,(\partial_s S_s)_{s=0} Fv\rangle
 =\langle Fw,F A^{-1}(1-D) A^{-1}F^* Fv\rangle
 =\langle w,v\rangle .
$$
For the left factor use $D^*w=0$ by normality, hence $(A^*)^{-1}F^*Fw=w$. The remaining mass and source matrix on the smaller space therefore retains the physical zero modes and their first mass response.

## Equivalent original normalization on the retained gauge fields

Take $\mathcal E_\epsilon$ from the [rank and probability estimate](adaptive_compensated_reduction.md). Its complement contributes at most $e^{-c_\epsilon V}$ to $\int(p_0+G_3)d\mu_\beta/Z_0$. The original word comparison bounds $T_B\le C_r G_3$, with $r$ fixed. Hence both omitted contributions in (1) are exponentially small in the ordinary massless vacuum units. In particular the restricted denominator divided by $Z_0$ is between $1-e^{-c_\epsilon V}$ and one. The unrestricted ratio $Z_{\rm top}/Z_0$ is uniformly bounded if and only if, for one fixed $\epsilon>0$, the following ratio is uniformly bounded for sufficiently large $N$:
$$
 c_B^{r/2}
 \frac{\displaystyle\int_{\mathcal E_\epsilon}
       P_0 |\det[S+\theta P(1-S)]|^{1/2}\,d\mu_\beta}
      {\displaystyle\int_{\mathcal E_\epsilon}
       P_0 |\det S|^{1/2}\,d\mu_\beta}.
$$
This equivalence uses one and the same positive scalar and the original gauge measure. The numerator contains a rank-$r$ modification and the denominator contains the complete residual vacuum. The comparison between these two integrals remains open.
