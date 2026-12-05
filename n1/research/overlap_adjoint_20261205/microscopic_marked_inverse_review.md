# Marked inverse on the detected charged patch

Issue #305, C14. I checked [the marked inverse theorem](microscopic_marked_inverse.md), Git blob __ecaf763198c9e7360419d215df3397ab6e310fe8__. Use its incoming Green patch, one fixed signed microscopic insertion, and its actual outgoing $D'$, averaging map $Q'$ and terminal lift $L'=D'+tQ'^*Q'$. Here $N=32b$, $t=(bc_b)^{-1}$, $c_b=(1-b^{-1})/2$, and $p_0$ is the strictly positive incoming Pfaffian. Almost everywhere on each image $K=\ker D'$ has dimension four and $Q'$ is injective on $K$. The identity $\operatorname{Re}L'=D'^*D'+tQ'^*Q'$ implies $\ker L'=K\cap\ker Q'=0$. [Detection](microscopic_defect_detection.md)

### Lower bound from all detected modes

Let $S$ be the endpoints of changed links and $P_S$ their site-coordinate projection. The marked columns are $y_i(z)=\mathrm{chir}\,(z-H')^{-1}e_i$ for an orthonormal coordinate basis of $P_S$, with $z$ on the fixed positive Wilson contour $\Gamma$. For every unit $\phi\in K$, the incoming Green estimate and the [uniform cubic decay](microscopic_defect_zero_modes.md) give $\|Q'\phi\|\le C/N$ and a fixed finite core about $S$ on which $\|\phi\|\ge1/2$. Each row of the incoming adjoint inverse has bounded square sum in four dimensions. Consequently $\|\chi D_0^{-*}\|\le C$ on projection to the core, and $\|D_0^*\phi\|\ge c$. Normality gives $D'^*\phi=0$. Adjointing the Wilson resolvent difference with the outgoing resolvent on the left of $H'-H_0=P_S(H'-H_0)P_S$ gives
$$
 c\le\|(D'-D_0)^*\phi\|^2
 \le C\int_\Gamma\|P_S(z-H')^{-*}\mathrm{chir}\,\phi\|^2\,|dz|
 = C\int_\Gamma\sum_{\substack{i\\\mathrm{marked\ columns}}}
               |\langle y_i(z),\phi\rangle|^2\,|dz|.
$$
The unchanged-side Wilson resolvent is uniformly bounded on the contour. This proves a lower operator bound on the Gram matrix of the marked columns compressed to the entire zero space.

For any column $y$, write $w=L'^{-1}y$, let $\Pi_K$ project onto $K$, and let $Q_K=Q'|_K$. The projected equation is $\Pi_Ky=tQ_K^*Q'w$. The least norm among vectors $u$ satisfying $Q_K^*u=\Pi_K y/t$ is attained by $t^{-1}Q_K(Q_K^*Q_K)^{-1}\Pi_K y$. Thus
$$
 \operatorname{Re}\langle y,w\rangle=\|D'w\|^2+t\|Q'w\|^2
 \ge t^{-1}\langle\Pi_Ky,(Q_K^*Q_K)^{-1}\Pi_Ky\rangle .
$$
The sum over columns and the contour integral defining $\mathcal S$ in the marked theorem therefore satisfy
$$
 \mathcal S\ge \frac{c}{t}\operatorname{Tr}_K[(Q_K^*Q_K)^{-1}]
             \ge c' N^3.
$$
By Hilbert–Schmidt Cauchy–Schwarz in the marked column index and contour length, $\mathcal S\le C\widetilde a_S$, where $\widetilde a_S^2=\int_\Gamma\sum_i\|L'^{-1}y_i(z)\|^2|dz|$. The previously used local inverse price itself is at least $c''N^3$ on this outgoing class.

### Undivided two-row coefficient

For the ordered rows $v^*$ and $(Cv)^T$, the original positive-exponent covariance gives the contraction $v^*[-(CL')^{-1}]Cv=-v^*L'^{-1}v$. In the [two-copy proof](microscopic_defect_contact_factorization.md), inserting these two rows on the defect copy consumes at most two of the four radical generators. The other two must arrive from the terminal copy and each carries one power of the cross-covariance parameter. For a marked $v=y_i(z)$, the two added rows have the uniform exponential envelope required by the trace estimate on the circle of radius $N^{3/2}$. This gives the claimed factor $N^{-3}$ for the two-row coefficient.

Here is a direct Pfaffian proof that also treats probes at arbitrary individual sites. In the physical convention $C$ is real unitary and $C^T=-C$, and $(L'^{-1})^T=C L'^{-1}C^{-1}$. For a complex fine vector $v$ set $q=C^{-1}\bar v$ and $W=vv^*+qq^*$. The insertion $CW$ is skew since $q^*=v^T C$ and $(Cv v^*)^T=-\bar v v^T C$. Moreover $q^*L'^{-1}q=v^*L'^{-1}v$. The Pfaffian of $C(L'+uW)$ is affine in $u$, since $CW$ has skew rank at most two. Differentiating at zero and using the two equal contractions gives
$$
 \operatorname{Pf}[C(L'+W)]-\operatorname{Pf}(CL')
       =\operatorname{Pf}(CL')\,v^*L'^{-1}v .
 \tag{1}
$$
The ordered Grassmann pair corresponds to $-CW$, in agreement with the minus sign above. [Physical Majorana matrix](measure_and_chiral.md)

Let $B=|D_0|^{-1/2}$ as in [the relative determinant estimate](microscopic_defect_source.md). Suppose $\|Bv\|+\|Bq\|\le C$. Then $\|BWB\|_1=\|Bv\|^2+\|Bq\|^2\le C'$. At least $\dim K-2$ zero directions remain in $K\cap\ker W$. Since $W$ is Hermitian it kills these same directions on the left and on the right. The two-sided rescaling estimate for $B L' B$ therefore applies to $B(L'+W)B$ using these directions. More explicitly, the original charge patch bounds the Gram matrix of their images by $B^{-1}$ above and below by uniform positive constants. On an orthonormal basis of their transformed span, the compression of $B(L'+W)B$ is bounded by $Ct\|Q'|_K\|^2\le CN^{-3}$ and both off-diagonal blocks by $Ct\|B\|\|Q'|_K\|\le CN^{-3/2}$. The complement is a contraction plus a bounded trace-norm perturbation, including $BWB$. Multiply the selected directions on both sides by $N^{3/2}$. Every scaled block is bounded and has bounded rank except the already bounded complementary perturbation of a contraction. Undoing both scalings in the determinant and taking its square root gives
$$
 \frac{|\operatorname{Pf}[C(L'+W)]|}{p_0}\le
 C N^{-3(\dim K-2)/2}.
$$
The same estimate without $W$ has $\dim K$ in place of $\dim K-2$. Thus (1) yields
$$
 \frac{T_b'}{p_0}|v^*L'^{-1}v|\le C N^{-3}
 \qquad(\dim K=4).
 \tag{2}
$$
The factor $c_b^{r/2}$ in $T_b'$ is retained. All marked $y_i(z)$ and their charge conjugates have bounded $B$-norm by their exponential site envelopes and the bounded $B$-norm on every unit site coordinate. This proves the upper bound on the positive marked susceptibility.

### The undivided Hilbert–Schmidt price

In fact the same upper bound holds for the full outgoing inverse price, including components orthogonal to its input column:
$$
 \frac{T_b'}{p_0}\,\widetilde a_S\le C N^{-3}.
 \tag{3}
$$
For each unit site-spin-color coordinate $e_x$, apply (2) to the four vectors $y+i^j e_x$, $0\le j\le3$. For every unit vector $e_x$ supported on one site, normality and the incoming Green kernel give
$$
 \|B e_x\|^2\le \||D_0|^{-1} e_x\|=\|D_0^{-1}e_x\|
 \le C\left[\sum_{\substack{j\ge0\\\mathrm{distance\ shells}}}(1+j)^{3-6}\right]^{1/2}.
$$
The same estimate holds for the unit vector $C^{-1}\bar e_x$ on that site. Expanding the exponentially localized $y=y_i(z)$ and $C^{-1}\bar y$ into site columns gives $\|By\|+\|BC^{-1}\bar y\|\le C$. Hence each polarized probe and its charge conjugate meet the bound in (2), uniformly in the location $x$, contour point $z$, and phase $i^j$. Complex polarization of (2), or taking the discrete coefficient of $i^{-j}$ in these four forms, gives
$$
 \frac{T_b'}{p_0}|e_x^* L'^{-1}y|\le C N^{-3}.
$$
Write $\Delta=D'-D_0$. The exact equation for $w=L'^{-1}y$ reads
$$
 w=D_0^{-1}y-D_0^{-1}\Delta w-tD_0^{-1}Q'^*Q'w .
$$
The first term has bounded norm by the exponential site envelope of $y$ and the square-summable site columns of $D_0^{-1}$. Its product with $T_b'/p_0$ is at most $CN^{-6}$ by the unmarked estimate. The Wilson change satisfies $|\Delta(x,u)|\le C\exp[-\mu d_N(x,S)-\mu d_N(u,S)]$. Summing the site columns of $D_0^{-1}$ against the first exponential gives
$$
 \|D_0^{-1}\Delta w\|\le C
 \sum_{\substack{u\\\mathrm{fine\ sites}}}e^{-\mu d_N(u,S)}\|w(u)\| .
$$
Its product with $T_b'/p_0$ is at most $CN^{-3}$ by the polarized bound, since the exponential has uniformly bounded sum. Finally accretivity and (2) give
$$
 \frac{T_b'}{p_0}\|Q'w\|\le
 \left[\frac{T_b'}{p_0}\cdot
   \frac{T_b'}{p_0}\operatorname{Re}\langle y,w\rangle/t\right]^{1/2}
 \le C N^{-4}.
$$
Here $t\|D_0^{-1}Q'^*\|\le C$ by the incoming row-sum bound. Combining the three terms gives $(T_b'/p_0)\|L'^{-1}y_i(z)\|\le CN^{-3}$ uniformly, proving (3) on summing the fixed number of marked columns and integrating on the fixed contour. Before division by the terminal source, its product with the inverse is equivalently the Pfaffian adjugate times the fixed $C$ and contact factor, which gives a continuous undivided representative at a singular lift.

For each placement of a single defect the outgoing gauge weight costs at most $Ce^{-a\beta}$ relative to the corresponding incoming weight. Haar-preserving changes of variables and at most $CN^4$ placements including both signs consequently bound both the sum of the positive marked susceptibility integrals and the sum of the undivided Hilbert–Schmidt price integrals by $C N e^{-a\beta}Z_{\mathcal C}$, with the same incoming patch vacuum integral $Z_{\mathcal C}$. These are the marked image integrals with the mark of each placement. [Physical gauge costs and positions](microscopic_defect_position_sum.md)

I accept (1) of the marked inverse theorem. Signed by OpenAI Codex, independent reviewer __source_review__.
