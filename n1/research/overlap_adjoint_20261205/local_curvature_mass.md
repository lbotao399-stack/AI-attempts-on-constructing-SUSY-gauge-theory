# A positive mass comparison supported on the local curvature rows

Issue #305, C14. Input main __5e0e6f2e3e51f0a328380e0d702810aa45a249cb__. Li Botao, operator. OpenAI Codex, derivation. Use the [cell matrix $G$ and lifted operator $A=D+G^2$](local_curvature_source.md). Let $B=(1+G^2)^{1/2}$ and $H=GB^{-1}$. Both are real symmetric and cell-diagonal, commute with chirality and spin charge, and $\|H\|<1$. Only $\operatorname{ran}G$ contributes to $H$. The residual operator is $\widehat S=B(1-GA^{-1}G)B$ and the common scalar is $w=p_A/\det B$. Below, determinants of such positive spin-color matrices refer to the full fine dimension, including multiplicities.

For a scalar $s\ge0$ with $s\|H\|^2<1$, put the **local mass matrix** $sH^2$ into the original fine Majorana operator as
$$
 D_{sH^2}=sH^2+(1-sH^2)^{1/2} D(1-sH^2)^{1/2}.
 \tag{1}
$$
This placement preserves the charge transpose. It uses the same smooth gauge-dependent $H$ at every mass level and the same gauge measure throughout. The positive comparison uses $\mu=\ell^2/b$ and the three values $s=\mu,\sqrt2\mu,\sqrt3\mu$. At sufficiently fine cutoff these all lie below one for the choice $\ell$ equal to the smallest ternary power at least $\beta^{1/4}$, $b=N/32$. Let $p(D_{sH^2})$ denote the normalized Pfaffian in the original orientation. The density
$$
 \Gamma(U)={p(D_{\mu H^2})^3\,p(D_{\sqrt3\mu H^2})
                      \over p(D_{\sqrt2\mu H^2})^3}
$$
is finite, strictly positive and at most one on **every** admitted gauge field, including all original zero-mode sectors. For fixed physical rank $r$ and every sufficiently fine cutoff,
$$
 p_0\le \Gamma,\qquad T_b\le C_r\Gamma.                              \tag{2}
$$
All three deformations have rank at most $C(E+V/\ell^4)$ as mass matrices, even though (1) acts on all fine coordinates. The gauge-independent scale $s$ multiplies the same operator on each cell. The original mean sources retain their transported paths, spin orientations and contacts.

### Exact mass transfer at every link configuration

Let $S=1-GA^{-1}G$. The identities $DA^{-1}G=GS$, $\operatorname{Re}D=D^*D$ imply $\operatorname{Re}S=S^*(1+G^2)S$ by expanding $\operatorname{Re}(GA^{-1}G)$ and using $\operatorname{Re}A=\operatorname{Re}D+G^2$. Consequently $\operatorname{Re}\widehat S=\widehat S^*\widehat S$. In finite dimension $2\widehat S-1$ is unitary, so $\widehat S$ is normal with singular values in $[0,1]$. The spin charge, chiral Hermiticity, and antiunitary symmetry are preserved by these operations. Also $0<w\le1$: $B^{-1}AB^{-1}$ is the compression of $D\oplus1$ by the isometry with components $B^{-1}$ and $GB^{-1}$. This proves the norm bound; positivity follows by accretivity and the original Majorana orientation. These identities also follow by the independent calculation in [the local-row review](local_curvature_source_review.md).

When $D$ is invertible, exact elimination gives
$$
 \widehat S^{-1}-1=H(D^{-1}-1)H .
$$
Thus $w\,p(\widehat S)=p_0$. Multiplying by the determinant of $1+sH(D^{-1}-1)H$ to the one-half power gives
$$
 w\,p\big(s+(1-s)\widehat S\big)=p(D_{sH^2}).                        \tag{3}
$$
Indeed the fine determinant ratio is precisely $\det[1+s(D^{-1}-1)H^2]$, by Sylvester's identity and the congruence in (1). At a singular field temporarily replace $D$ by $m+(1-m)D$ for $m>0$, compute both determinants with the same $G,B,H$, and take the fixed-field limit $m\downarrow0$. The determinant identities above are algebraic before the limit; they need no overlap circle for the regularized residual matrix. At the endpoint the signs in (3) are fixed: for $s>0$ the residual massive matrix is strictly accretive for $s\le1$, and $D_{sH^2}$ is accretive with no kernel. For the latter statement its real part is the sum of $sH^2$ and the congruence of $D^*D$ by $(1-sH^2)^{1/2}$. A null vector would obey $Gv=0=Dv$, contradicting (1) of the local-row proof. The normalized Pfaffians are positive by the same real-structure continuation that defines $p_A$. At $s=0$ continuity gives the unsquared orientation, also through exact zeros. This establishes (3) for the full interval used here.

### Original source domination

The half-overlap mass law applied to $\widehat S$ and (3) give
$$
 \Gamma=w\prod_{\substack{j\\\mathrm{residual\ singular\ slots}}}
 \left({[u_j+x(1-u_j)]^3 [u_j+3x(1-u_j)]\over
                   [u_j+2x(1-u_j)]^3}\right)^{1/4},
 \qquad u_j=\sigma_j(\widehat S)^2,\quad x=\mu^2 .
 \tag{4}
$$
Every inactive slot has $u_j=1$ and contributes exactly one. Denote the expression inside parentheses by $g(u_j)$. The [three-mass scalar inequality](compensated_mass_sharp_constants.md) gives $u\le g(u)\le1$ and $g(u)\ge 3x/8$ for $0\le u\le1$, $3x\le1$. At $u=0$ its value is $3x/8$. This gives $p_0\le\Gamma\le1$ including charged sectors.

Under the exact residual congruence, the mean row becomes $Y=b^{-1/2}Q_b A^{-1}GB$ and the scalar $w$ multiplies its undivided polynomial for $\widehat S$. It satisfies $\|Y\|^2\le C\mu$ by the local-row estimate and boundedness of $B$. The low top word with just the original contact has absolute value
$$
 c_b^{r/2} w
 \left|\det\big[\widehat S+c_b^{-1}C^{-1}Y^T C_{\rm term}Y\big]\right|^{1/2}.
$$
Here $C_{\rm term}$ is the charge matrix on the terminal coordinates. The formula follows by the finite Grassmann block determinant, first for invertible matrices and then as an identity for the undivided top. Its determinant modulus is independent of the overall source orientation. The update has rank at most $r$ and norm at most $C_r\mu$. Divide it on both sides by the positive fourth root of $g(\widehat S^*\widehat S)$. After this congruence the unperturbed matrix is a contraction by normality and $g(u)\ge u$. The added term has norm at most $C_r\mu/\sqrt{3x/8}\le C'_r$. At most $r$ singular values of the sum exceed one, and each is at most $1+C'_r$. Restoring the determinant factors proves that the low top coefficient has modulus at most $C_r\Gamma$. The pointwise error in [the source transfer (3)](local_curvature_source.md) is at most $C_r\mu T_b$, so for sufficiently fine cutoff it can be absorbed to give (2) with the original top word. Absolute bounds for each original word with bounded rows now follow by fixed-rank top dominance.

### Cost at high residual singular values

For $0<\alpha<1/3$ retain in (4) only the mass changes in slots with $\sigma_j(\widehat S)\le N^{-\alpha}$. In the other slots restore $u_j^{1/4}$; keep the scalar $w$. Write $\Gamma_{\rm kept}$ for this positive density. On the energy shell $E\le C_0 V/\beta$ the number of active slots is at most $CV/\beta$. The [compensated scalar logarithm](compensated_physical_mass.md) obeys $0\le\log[g(u)/u]\le 2[x(1-u)/u]^3$ for $u>0$. Therefore
$$
 1\le {\Gamma\over\Gamma_{\rm kept}}
 \le \exp\!\left(C {V\over\beta}\mu^6 N^{6\alpha}\right)
 \le \exp\!\left(C\beta^2 N^{6\alpha-2}\right).
$$
The excluded gauge shell costs at most $C e^{-2V} Z_0$ even for $\Gamma$, since $\Gamma\le1$ and the shell has the [absolute bare-gauge tail](massless_source_action_range.md). Thus a cutoff-independent bound on the integral of $\Gamma_{\rm kept}$ on the shell divided by $Z_0$ suffices for C14 on this physical grid. This is a sufficient positive-mass comparison. The exact modulus of the low top coefficient in the cell construction gives the two-sided equivalent criterion. The normalization of these residual soft slots remains open.

Signed by OpenAI Codex.
