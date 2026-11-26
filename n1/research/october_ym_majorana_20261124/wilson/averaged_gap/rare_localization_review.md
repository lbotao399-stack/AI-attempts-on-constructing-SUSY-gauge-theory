# Independent AI scope review of localization near the union of bad cells

Human operator Li Botao. Reviewer OpenAI Codex, independently assigned from the theorem's drafting agent. Wilson–Majorana B08, 26 November 2026. Inputs: [PR167][pr], the [good-cell comparison][good] and the [two-threshold reduction][reduction]. The estimates below are deterministic in the original fine and intermediate fields and the admissible tags.

**Verdict.** Fix $h=1/72$ and the mass cap of the good-cell theorem. The complete left and right singular subspaces for $s\le h$, together with their respective fine lifts, satisfy an exponential operator-norm bound in the graph distance from the union $\mathcal B$ of all bad nine-cells. It also holds relative to the vector's own bad intermediate coordinates, with an additional uniform factor. The estimate does not count modes or require a gap between singular values inside the window.

**Deleted joint operator.** From the physical joint matrix $\mathcal L$ retain every original fine site and all intermediate sites lying in good cells; call the compression $J$. The good local joint bound is $c=121997/4104000$. In a bad cell the remaining fine form has lower bound $2/49-1/2592=5135/127008>c$. The omitted fine edges are nonnegative. Therefore $\operatorname{Re}J\ge cI$ and $s_{\min}(J)\ge c$. In the direct sum of the right and left copies, put
$$
A=\begin{pmatrix}0&J^\dagger\\ J&0\end{pmatrix},
\qquad P=\text{projection onto the retained intermediate slots in both copies}.
$$
The minimum absolute eigenvalue of $A$ is at least $c$. For real $|s|\le h$, the selfadjoint pencil $A-sP$ has least singular value at least $c-h=64997/4104000$. Its norm is at most $18+h$, using the established original joint norm bound. It has range one in the final-cell graph. The Neumann series for $(A-sP)^2$ divided by $(18+h)^2$ consequently proves exponential decay: in the inverse series the factor of order $n$ has range at most $2n+1$ and geometric ratio $1-(c-h)^2/(18+h)^2$.

Here is a sharper common weight bound. For any set $Y$ of cells let $W$ multiply all slots of a cell at graph distance $d$ from $Y$ by $e^{ad}$. On off-cell blocks only the fine Wilson hopping appears; each oriented face shift has norm at most one in either copy. This follows from the Wilson projector factor $(1\pm\gamma_\mu)/2$, unitary transport, and restriction to the corresponding face. There are eight oriented neighboring directions. For each fixed direction the face blocks have disjoint domain and output faces across cells. The same bound holds for the doubled shift with the two adjoint orientations. The block norm inequality therefore gives
$$
\|WAW^{-1}-A\|\le8(e^a-1),\qquad
a=\log\bigl(1+(c-h)/16\bigr)>0 .
$$
The diagonal $P$ commutes with $W$. By the singular-value perturbation bound,
$$
\|W(A-sP)^{-1}W^{-1}\|\le\frac2{c-h}.
$$
In particular the norm from cells in $Y$ to cells at distance at least $r$ is at most $2e^{-ar}/(c-h)$. All constants are independent of the torus size, fields, geometry of $\mathcal B$, and singular-value multiplicity.

**Whole subspace.** Let $D$ be the selfadjoint doubling of the physical $L_2$, with $L_2$ in the lower off-diagonal block. Let $E$ be the range of its spectral projector on $[-h,h]$, $S=D|_E$, and identify each $v\in E$ with its pair of intermediate right/left coordinates. Thus $\|S\|\le h$. This range is the direct sum of the two respective singular spectral spaces, including both zero kernels. Lift its right component $v_R$ by $x_R=\sqrt3 L_1^{-1}Q_1^\dagger v_R$ and its left component $v_L$ by $x_L=\sqrt3 L_1^{-\dagger}Q_1^\dagger v_L$. The two physical first joint rows vanish exactly. Define $X:E\to\operatorname{dom}A$ by retaining the two fine lifts and the good intermediate coordinates. Write $T:E\to\text{bad intermediate slots}$ for restriction to the omitted intermediate coordinates in both copies. Block multiplication of the full doubled joint matrix gives the exact operator equation
$$
A X-PXS=F .
$$
Here $F$ is minus the retained/omitted block of the full doubled joint matrix applied to $T$. Its only outputs are fine slots inside bad cells: $Q_1^\dagger$ acts inside the bad cell and $Q_2^\dagger Q_2$ maps each bad cell's intermediate space back into that same cell. Consequently $\|F\|\le\sqrt3\|T\|$. For $Y=\mathcal B$, $WF=F$. If $\mathcal B$ is empty, $E$ is zero by the full gap.

To bound arbitrary combinations of modes, first take the norm of this equation as an operator **on all of $E$**. Inverting $WAW^{-1}$ costs at most $1/[c-(c-h)/2]$. Since $\|S\|\le h$, absorption gives
$$
\|WX\|\le\frac{2\sqrt3}{c-h}\|T\|,\qquad
\|1_{\{d\ge r\}}X\|\le\frac{2\sqrt3}{c-h}e^{-ar}\|T\|.
$$
This is valid for either singular subspace by placing its vector in only the appropriate copy. The estimate includes all fine components and, for $r\ge1$, all intermediate components on the indicated region.

The inverse lower bound of the restriction $T$ on $E$ allows a stronger per-vector statement. Set $M_2=4+3/(1/54-1/2592)$, an upper bound for $\|D\|=\|L_2\|$. On intermediate vectors supported only on good cells, both $L_2$ and $L_2^\dagger$ have norm from below $c$ times the input norm, by evaluating the true joint Schur form (and its adjoint Hermitian part). For $v\in E$ write $v=v_G+v_B$. Then
$$
c\|v_G\|\le\|D v_G\|\le h\|v\|+M_2\|v_B\|,
\qquad
\|v\|\le\frac{c+M_2}{c-h}\|Tv\|.
$$
Combining the two estimates, using $\|T\|\le1$, gives
$$
\|1_{\{d\ge r\}}Xv\|\le
\frac{2\sqrt3(c+M_2)}{(c-h)^2}e^{-ar}\|Tv\|.
$$
For a single eigenvector of $D$ the pencil equation directly gives the smaller prefactor $2\sqrt3/(c-h)$ relative to its own bad coordinates. The subspace proof avoids asserting bounds on $TS^jv$ in terms of $Tv$ without proving the injectivity estimate.

**Hermitian spectral window.** One can also control the intermediate spectral subspace of $H=\operatorname{Re}L_2$ for all eigenvalues at most $h$. On the source's negative mass cap its lower floor is at least $-3/2591>-h$. Thus the norm of $H$ on this subspace is at most $h$. For weights constant on nine-cells $Q_1$ intertwines fine and intermediate weights exactly, and $Q_2^\dagger Q_2$ commutes with the corresponding intermediate weight. Let $\alpha=1/54-1/2592$ and take a smaller $a>0$ such that $\delta=8(e^a-1)\le\min\{\alpha/2,\alpha^2(c-h)/12\}$. The norm of the weighted perturbation of $L_1$ or $L_1^\dagger$ is at most $\delta$, so the weighted perturbations of $L_2$, $L_2^\dagger$ and $H$ have norms at most $3\delta/[\alpha(\alpha-\delta)]\le(c-h)/2$. On good intermediate sites the Hermitian compression of $H$ is at least $cI$. In the corresponding eigen-subspace equation, the forcing into the good sites is now $-1_G H1_B$ applied to the bad restriction. Its weighted norm is at most $M_2+(c-h)/2$ times the restriction norm because $W=1$ on the bad coordinates. The identical absorption and restriction-injectivity argument gives the whole Hermitian spectral window exponential decay in intermediate norm. This proof allows its nonlocal Schur couplings.

The decay measures distance from the union of bad cells; it does not locate each mode at one specified cell. It gives no lower bound on the singular values inside the retained window or on the signed Ward normalization. The rational margins and all operator equations were independently checked in this analytic AI review. No cluster computation or external posting was used.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[good]: absolute_joint_mean.md
[reduction]: rare_center_reduction_review.md
