# Physical first-coarse Ward sources on disjoint endpoint boxes

Issue 149, Wilson–Majorana B08.3. Li Botao and OpenAI Codex. At $t=N/3$, each individual original clover insertion can be transferred to the first coarse fermion using a Dirichlet solve on a four-dimensional box of radius $o(N)$ about that insertion. The two physical histories retain their original Wilson sea and their full first-coarse cofactor. The scope includes the positive endpoint $m=1/2592$ and the two running endpoints $m=\pm12/(25\beta)$ with $\beta=4\log N/K_0$, $K_0>0$ fixed. The absolute product errors admit explicit bounds at the original physical decay scales. In the unrestricted experiment the boxes can also be chosen to give vanishing errors in the original positive Wronskian units.

**The coarse cofactor acting on local rows.** Write $D=D_W(m)$, $Q=Q_1$, $L=D+Q^*Q$, $G=L^{-1}$ and $D_1=3I-3QGQ^*$. For each matrix $X$, let $P_X=\operatorname{Pf}(C_X X)/\operatorname{Pf}(C_X)$ be its Pfaffian in its own oriented charge measure. Write $V_c=(N/3)^4$ for the first coarse volume. The inverse identity $3D_1^{-1}=I+QD^{-1}Q^*$ and the Gaussian vacuum normalization give the following undivided operator on coarse sites:
$$
  3^{1-6V_c}P_L(P_{D_1}D_1^{-1})=P_D I+Q(P_DD^{-1})Q^*.                 \tag{1}
$$
Both sides extend through physical zeros by continuity in mass, since the two weighted inverses are polynomial cofactors and $L$ remains invertible. The complete fine two-row coefficient is $P_DG$ plus (1) between $GQ^*$ at the sink and $QG$ at the source. In particular (1) bounds the **physical** coarse cofactor, including the full eliminated Pfaffian. [Original fieldwise source identity](first_coarse_ward.md)

Let $\Omega_s(R)$ be the union of the entire centered first-block cells meeting the closed cube of radius $R$ about the individual fine insertion site $s$. The distance defining the cube is the maximum of the four periodic coordinate distances. Its sites lie within radius $R+2$. Let $G_s$ be the inverse of the compression of $L$ to $\Omega_s(R)$, extended by zero on its complement. In the sink conversion use the original clover row at $s$ times $G_s Q^*$. In the source conversion use $QG_s$ applied to its original clover column at its own site. The clover has its original four leaves. Each converted source uses only fine links in its own box for $R\ge2$. The surviving coarse sites have their full spin/color spaces. In every original spatial sum, the box is centered anew at the site of that summand.

**Dirichlet estimate and the boundary leg.** Set $a=\log(51/49)$ and $C=15654135840/4438159$. The [cell variance and tilted first-lift floor](first_coarse_ward_review.md) give $\|G(x,y)\|\le C e^{-a d_\infty(x,y)}$, where $d_\infty$ denotes the cube distance. Indeed the same proof applies in any of the four directions: the projected Wilson shifts in that direction are orthogonal, the original spin seam is unitary, and each of the three parallel layers of a cell has 27 sites. Choose a maximizing coordinate for $x,y$. Compression commutes with each diagonal tilt, so the same pointwise bound holds for $G_s$. Write $E$ for the orthogonal projection onto the box and $G_s$ for its extended inverse. Direct multiplication gives
$$
 (G-G_s)E=-G(I-E)LE G_s,\qquad
 E(G-G_s)=-G_s EL(I-E)G .                                                  \tag{2}
$$
The two off-diagonal blocks of $Q^*Q$ across the box vanish, since the box contains whole cells. Each edge in (2) is therefore a nearest-neighbor Wilson hop of norm at most one. Its inside endpoint has $d_\infty$-distance at least $R$ from $s$, since its outside endpoint has integer distance at least $R+1$. Each differentiated conversion in a telescoping product consequently supplies a Dirichlet leg of length at least $R$. Relation (2) uses the two different multiplication orders even for a nonnormal $L$.

**Physical size of a local replacement.** For $m=1/2592$ put $\alpha=\log(2593/2592)$. The fine two-row cofactor between sites $x,y$ has norm at most $P_D e^{-\alpha d_0(x,y)}/m$, with $d_0$ their periodic temporal distance and $P_D>0$. This follows from the temporal shift expansion. For either running mass use the [absolute bordered-cofactor bound][border] with
$$
 e^\alpha=1+m+[(1-\theta)u-\eta]/\beta ,
 \qquad (1-\theta)u-\eta>12/25,\qquad \theta,\eta>0 .
$$
Use the [reweighted four-dimensional coefficient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md) $u=77/100$ on all unrestricted $3\mid N$. The same coefficient applies on the refinements and observation ranges of the [prescribed-product and prescribed-connection theorem](observed_bare_angular.md). In a site spin-color basis, every entry of $P_D D^{-1}(x,y)$ divided by the fieldwise positive auxiliary body costs at most $C_{\theta,\eta}\beta e^{-\alpha d_0(x,y)+Hdv}$, where $v$ counts defective sites and $d=u/\beta$. The corresponding absolute vacuum bound costs $e^{Hdv}$. After integration the auxiliary expectation of $e^{Hdv}$ and the auxiliary-to-signed vacuum ratio are bounded uniformly. Multiplying either coefficient by uniformly bounded, link-dependent operators before integrating is therefore allowed. At positive mass the fieldwise estimate applies under every positive terminal likelihood with nonzero vacuum. [Positive-mass temporal expansion](forward_spin_sources.md)

Let $P_R,\widehat\delta_R$ be the numerator and fitting determinant formed with these box solves in all six rows, dropping the direct fine term and retaining (1) on each independent history. For integer $2\le R\le t-2$ and all sufficiently large $N$, a fixed polynomial in $N,\beta$ bounds
$$
 \frac{|P-P_R|+|\widehat\delta-\widehat\delta_R|}{Z_m^2}
 \le \operatorname{poly}(N,\beta)\,e^{-2\alpha t-(a-\alpha)R}.          \tag{3}
$$
For two admissible observations the denominator is $Z_m(T_1)Z_m(T_2)$. To prove this, expand the two alternatives in (1) in fine site and spin-color entries. Every unrestricted or restricted inverse leg of length $l=d_\infty(x,y)$ costs $C e^{-a l}$. The middle fine cofactor, when present, costs the temporal exponential $e^{-\alpha d_0}$. In the other alternative its place is taken by the site identity and the absolute vacuum. Each $Q$ or $Q^*$ connects a fine site to its coarse center at temporal distance at most one. A crossing hop in (2) adds at most one more fine step. The periodic triangle inequality now bounds the sum of the inverse-leg lengths and the middle temporal distance below by the external separation minus a fixed constant. Since $a>\alpha$ eventually, a leg with $l\ge R$ supplies the additional factor $e^{-(a-\alpha)R}$. The direct fine contact costs $e^{-a(t-1)}$ and satisfies the same one-row error bound. Each expansion uses a fixed number of site sums, bounded clover coefficients and fixed spin-color dimensions. Its prefactor is polynomial, including the two shifts in the centered difference. Each full row costs a polynomial times $e^{-\alpha t}$ in its own signed vacuum units. The local row equals the full row plus the bounded error. Subtracting the two independent-history products gives (3).

**Running masses.** Take $R=\lceil B N/\beta\rceil$, $B>0$ fixed. For the applicable value of $u$, (3) gives the explicit signed-vacuum error
$$
 \limsup_N\frac\beta N\log
 \frac{|P-P_R|+|\widehat\delta-\widehat\delta_R|}{Z_m^2}
 \le -\frac23(u\pm12/25)-B\log(51/49),
 \qquad m=\pm12/(25\beta).                                               \tag{4}
$$
Here $N$ tends to infinity before $\theta,\eta$ decrease to zero. The same estimate is uniform over each admissible pair of prescriptions in its own vacuum units. The source and sink boxes are disjoint eventually for every term at the three original separations.

**Original Wronskian units.** In the unrestricted experiment write $\lambda_N$ for the least eigenvalue of the original positive two-plane Wronskian $\mathcal W(N/3)$. At fixed positive mass the [positive endpoint comparison][wronskian] bounds $\mathcal W$ below by a constant times the tensor product of the two spin Gram floors. For $\ell=\lfloor\beta^p\rfloor$ with $0<p<1/60$, their [physical floor](current_fourier_tail_review.md#input-exponents) gives, with $M=\log(2593/2592)$ and $g^2=4/\beta$,
$$
 \lambda_N\ge c_m g^4 \ell^{-12} e^{-2Mt}160^{-2(t-\ell)/\ell}.
$$
Thus $R=\lceil (2\log160/[3(a-M)]+\epsilon)N/\ell\rceil$, $\epsilon>0$, gives an upper logarithmic rate for (3) divided by $\lambda_N$, at speed $N/\ell$, of $-(a-M)\epsilon$. At the running endpoints the [all-period theorem][angular] gives $N^{-1}\log\lambda_N\to0$. For these endpoints one admissible radius in Wronskian units is
$$
 R_N=\left\lceil\frac2a\left[(\log N)^2+\max(0,-\log\lambda_N)\right]\right\rceil=o(N).
$$
In fact $a-\alpha\ge a/2$ eventually, so (3) divided by $\lambda_N$ is at most a polynomial times $e^{-(\log N)^2}$. This choice depends only on the positive Wronskian. The signed endpoint comparison still requires control of the retained electric and magnetic weights.

[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
