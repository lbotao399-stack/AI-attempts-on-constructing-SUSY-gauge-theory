# Two spectral edges of a sampled second lift

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026. Wilson–Majorana, B08. Consider tori $9N\to3N\to N$ along $4\mid N$, the original flat fine $U$ of PR #167 with temporal seam $i\sigma_3$, fixed $-1/2592\le m<0$, and fixed finite $z=\beta\,\mathrm{penalty}\ge0$. Only the outgoing intermediate gauge links are sampled. Their noises relative to coherent coarse transport are independent. The antiperiodic spin seam cancels the adjoint holonomy on the two charged colors, so both have periodic effective shifts. Write $a=1+m$, $g=3m/a$, and $h=1/54+m>0$. The first lift obeys $\|L_1^{-1}\|\le h^{-1}$ and $\operatorname{Re}D_1\ge gI$. For $L_2=D_1+Q_2^\dagger Q_2$ the two limits are
$$
\lambda_{\min}(\operatorname{Re}L_2)\longrightarrow g,
\qquad s_{\min}(L_2)\longrightarrow0
$$
in probability and in mean, with respect to this conditional gauge law. Here $s_{\min}$ is the least singular value. The two conclusions use different periodic intermediate patterns. [First-step bound][floor] · [Lift, spin structure and patterns][pr] · [Outgoing product distribution](conditional_coarse_gap_review.md)

**Probability of a good box.** Take $s^4$ complete second cells, with finite extent $s$ in each of the four final-lattice directions. Each cell contains 216 internal positive intermediate bonds. All shortest paths of $Q_2$ stay inside that cell. Prescribe the deterministic intermediate links on these bonds to within adjoint operator distance $\delta$, $0<\delta<2$. Each bond density is at least $e^{-2z}$ relative to Haar. The Haar mass of one tolerance ball is $[2u-\sin(2u)]/\pi$, $u=\arcsin(\delta/2)$, from the two fundamental central lifts and the density $2\sin^2\theta/\pi$. Consequently each box has success probability at least
$$
p=\left(e^{-2z}\frac{2u-\sin(2u)}{\pi}\right)^{216s^4}>0.
$$
Take $N>s+1$. There are $B_N=\lfloor N/s\rfloor^4$ disjoint such boxes. The probability that all fail is at most $e^{-pB_N}$. The target patterns respect the seam, and the estimates also hold using boxes away from it. A path has length at most four. Telescoping its unitary factors and summing the normalized disjoint-cell averages gives $\|(Q_2-Q_2^*)y\|\le4\delta\|y\|$ for fields supported in a successful box. The local positive contractions then give $\|(Q_2^\dagger Q_2-Q_2^{*\dagger}Q_2^*)y\|\le8\delta\|y\|$. A star here labels the prescribed reference connection. [True-kernel density][gauge] · [Telescoping the actual maps][stability]

**Hermitian edge.** First choose $\cos\theta=-1/8$ in PR #167's relative gauge change. It kills each cellwise constant charged spinor under $Q_2^*$, since its uniform two-dimensional color amplitude is $(1+8\cos\theta)/9=0$. Use intermediate test fields $y$ equal to such a spinor in each cell multiplied by the product of the four envelopes $\sin(\pi j/(s+1))$, $1\le j\le s$, and zero outside the box. Normalize $\|y\|=1$. The fine field $v=Q_1^\dagger y$ has norm one and is constant on each fine $9^4$ supercell in the charged coherent frame. For $\lambda_s=2-2\cos(\pi/(s+1))$, in each direction $\mu$ one has
$$
\|(I-T_\mu)v\|^2=\lambda_s/9,\qquad
\operatorname{Re}\langle v,D_W(0)v\rangle=2\lambda_s/9,
\qquad \|D_W(0)v\|,\ \|D_W(0)^\dagger v\|\le4\sqrt{\lambda_s}/3 .
$$
The first equality counts one boundary layer per nine-site direction and uses the one-dimensional Dirichlet sine eigenvalue. The second is the Wilson Laplacian identity. The last bound uses the two complementary spin projectors in each direction, the same scalar sine envelope for both, and then the triangle inequality over the four directions.

Set $E=L_1-aI$. Coisometry gives $Ev=D_W(0)v$ and $E^\dagger v=D_W(0)^\dagger v$. Use the exact identity $L_1^{-1}=a^{-1}I-a^{-2}E+a^{-2}E L_1^{-1}E$ in $D_1=3I-3Q_1L_1^{-1}Q_1^\dagger$. On a successful box the normalized trial has
$$
0\le\langle y,(\operatorname{Re}L_2-g)y\rangle
\le\frac{2+16/h}{3a^2}\lambda_s+16\delta^2 .
$$
For any requested accuracy, first fix $s,\delta$ making the last bound smaller than that accuracy, then let $N$ grow. For all samples, $g\le\lambda_{\min}(\operatorname{Re}L_2)\le g+1$, since a global charged constant has $D_1$-value $g$ and $Q_2$ is contractive. This gives convergence in mean as well. [Cancellation and exact zero-momentum value][cancel]

**Least singular value.** For this conclusion use the different angle in PR #167, equation (13), evaluated at this fixed $m$. The complete eight nonzero charged aliases in its defining average and all first-step aliases are included. The angle and zero mode are independent of $N$: the contributing intermediate momenta have components $0,\pm2\pi/3$ at every admitted side. For a constant final charged spin-color vector $w$, let $\chi=D_1^{-1}Q_2^{*\dagger}w$ and $\psi=\sqrt3 L_1^{-1}Q_1^\dagger\chi$. PR #167 proves $L_2(V^*)\chi=0$ and the full joint null equation for $(\psi,\chi)$. Both fields have the period of one final cell in coherent charged frames. Their eight-dimensional space contains two charged colors and all four spinors. On a single such period the estimate $\|\psi\|_{\rm cell}\le\sqrt3\|\chi\|_{\rm cell}/h$ follows from the same inequality on the torus, dividing by the square root of its cell count. [Tuned angle and joint null modes][null]

Multiply both sections by the same product sine envelope $\eta$ used above, constant on each final cell. $Q_1,Q_1^\dagger$ intertwine the two cutoffs exactly, and $Q_2^{*\dagger}Q_2^*$ preserves every second cell. Applying the joint matrix to $(\eta\psi,\eta\chi)$ leaves only $e=[D_W,\eta]\psi$ in the fine slot. Eliminating that slot gives the exact expression
$$
L_2(V^*)(\eta\chi)=\sqrt3\,Q_1L_1^{-1}e.
$$
For each of the eight oriented Wilson shifts, the commutator is supported on a supercell face. Sum $|\eta_j-\eta_{j\pm1}|^2$ over all cell indices: its value is $\lambda_s\|\eta\|_{\ell^2(\mathrm{cells})}^2$. The squared norm of the periodic field on one such face is bounded by its full cell norm. The Wilson spin projectors have norm one. It follows that $\|e\|\le8\sqrt{\lambda_s}\|\eta\|_{\ell^2(\mathrm{cells})}\|\psi\|_{\rm cell}$. Since $\|\eta\chi\|=\|\eta\|_{\ell^2(\mathrm{cells})}\|\chi\|_{\rm cell}$, on every successful box
$$
\frac{\|L_2(V)(\eta\chi)\|}{\|\eta\chi\|}
\le\frac{24}{h^2}\sqrt{\lambda_s}+8\delta .
$$
The bound holds for every linear combination of the eight localized null modes. The probability bound now gives $s_{\min}(L_2)\to0$. For every draw, applying $L_2(V)$ to a normalized global tuned null mode costs at most one, since the difference of two positive contractions has norm at most one. Thus $0\le s_{\min}(L_2)\le1$ also gives convergence in mean. This proof uses only the first gapped inverse after localization. A 60-decimal replay tested the scalar and all four Clifford components in the periodic null equation at $m=-1/2592,-1/10000$ with residuals below $10^{-45}$, and the Dirichlet face constant at four box sizes. [Finite numerical checks](verify_rare_box.py)

**Positive density of low modes.** Fix $b>0$. In either construction choose $s,\delta$ so that the Hermitian trial error is at most $b/2$, or respectively the singular-vector residual is at most $b/\sqrt2$. In the first case every normalized trial has squared projection at least $1/2$ on the spectral subspace of $\operatorname{Re}L_2$ in $[g,g+b]$. In the second case use the spectral subspace of $L_2^\dagger L_2$ in $[0,b^2]$. Choose eight orthonormal trials per successful box. Distinct boxes have disjoint trial supports. On summing the squared projection norms, the relevant spectral rank is at least four times the number of successful boxes. With probability at least $1-e^{-p B_N/8}$ that count is at least $p B_N/2$, by independence and the binomial lower-tail bound. The intermediate spin-color dimension is $12(3N)^4$, so a fixed positive fraction survives in the thermodynamic limit for each fixed tolerance. For $b<-g$, the first interval is entirely negative.

The two reference angles need not occur on the same bonds. At fixed tolerances their boxes can be taken from disjoint halves of the torus, yielding both statements simultaneously. The estimates hold at fixed original mass and finite outgoing-kernel stiffness. They do not control the second-kernel and Pfaffian reweighting, logarithmic-volume coupling schedules, or the signed derivative required by the B08 Ward condition.

[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/complete_mass_recentering.md
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L42-L135
[cancel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L138-L205
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L236-L286
[stability]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L505-L528
[gauge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L53-L72
