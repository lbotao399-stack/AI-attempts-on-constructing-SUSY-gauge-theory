# The actual vacuum-divided source norm in the angular mass interval

Li Botao, human operator. OpenAI Codex, B08/C14, [Issue 107][issue], input [1a8b459f][input]. The November [integrated source test][nov] places the norm inside the integral, while the [marked chiral comparison][su5] requires its vacuum normalization. On the original thermal $N^4$ lattice with $3\mid N$, $\beta=4\log N$, $g^2=4/\beta$, take $-b/\beta\le m\le1/2592$ inside the bare cap and fix $0<b<77/100$. Put $a=\max(c_b/\beta,m)$ as in [the all-period normalization](all_period_clipped_normalization.md). The original oriented Pfaffian is $p$, its absolute probability is $\nu_{\rm abs}$, and $\nu_{\rm clip}$ is the probability proportional to $H_a e^{-\beta E}$ with $H_a=\prod_j\max(a,\sigma_j)$ over its singular pairs. For each fixed $0<z<1/4$ we obtain, uniformly for all sufficiently large admitted periods,
$$
 1\le\mathbb E_{\rm clip}(H_a/|p|)^z\le 1+C_{b,z} e^{-c_{b,z}\beta^2},\qquad
 1\le\mathbb E_{\rm abs}(H_a/|p|)^{1+z}\le 1+C_{b,z} e^{-c_{b,z}\beta^2}.       \tag{1}
$$
At each physical zero the undivided source coefficient is defined by saturation. The zero set has probability zero under both of these absolutely continuous measures: the analytic Pfaffian is nonzero at the flat thermal field. If $m\ge c_b/\beta$ accretivity gives $H_a=p$, so below we may take $a=c_b/\beta$.

## Forcing the Neumann form with a sparse set of internal spatial links

Use the original four-dimensional angular rectangles, the mark that their covariant Neumann half-Laplacian has a mode below $(77/100)/\beta$, and the [joint marked-box law][angular]. Fix a nonempty set of rectangles and denote by $v$ the sum of their volumes. Every side lies between fixed positive multiples of $\sqrt\beta$. For an absolute sufficiently small $c>0$ choose $k=\lfloor c\beta^{1/4}\rfloor$. Divide each side into intervals in $[k,2k]$, and use their rectangular products as smaller boxes. This takes at most $C v/\beta$ such boxes, with $C$ independent of $N$. In each box choose a site internal in spatial direction 1. Place two elementary squares at it in the directions $(+1,+2)$ and $(-1,+3)$, choosing the root so both lie inside. Their eight links are distinct. Prescribe identity on three links of each square and choose the fourth to give a rotation through $\pi$ about one color axis on the first square, and about an orthogonal color axis on the second. Every prescribed rotation has a fundamental lift. The values of every remaining link may be arbitrary. The construction also leaves the temporal links untouched.

For a spin-color vector field $\psi$ in a small box let $E_{\rm box}(\psi)$ be its original covariant Neumann quadratic form, half the sum of squared covariant differences on internal edges. Each four-edge telescope bounds the squared discrepancy of the root vector under its holonomy by eight times the sum of the corresponding edge energies. The two rotations have no common fixed color: the sum of their two squared-discrepancy matrices has eigenvalues $4,4,8$. Thus $|\psi(\mathrm{root})|^2\le C E_{\rm box}(\psi)$. The temporal spin seam has trivial product on every elementary loop and does not enter these spatial squares.

Put $f(x)=|\psi(x)|$ on this box. Unitarity bounds the scalar Neumann energy of $f$ by $E_{\rm box}(\psi)$. For its scalar counting mean $\bar f$ one has $|f(x)-\bar f|^2\le C E_{\rm box}(\psi)$ at every site uniformly in $k$. Indeed the nonconstant product cosine modes with wave numbers $n_i=0,\ldots,l_i-1$ on sides $l_i\in[k,2k]$ have squared amplitudes at most $16/\prod_i l_i$ and Neumann eigenvalues at least $c_1|n|^2/k^2$. There are $O((1+r)^3)$ indices in the shell $r\le|n|<r+1$ in four dimensions. The mean-zero Green diagonal is thus bounded by $C k^{-2}\sum_{1\le r\le4k}(1+r)^3/r^2\le C'$. Apply Cauchy–Schwarz in that eigenbasis. Taking $x$ first at the root and then anywhere in the box gives $\sum_x |\psi(x)|^2\le C k^4 E_{\rm box}(\psi)$. Choose $c$ so that the form lower bound exceeds $(77/100)/\beta$ for every small box. Restoring discarded edges only raises the energy. Prescribing at most $C v/\beta$ internal spatial links has therefore removed every mark in the specified set, regardless of the other links. It changes no Neumann form in another original rectangle.

## Conditional negative moment and the cost of an exact mark set

For a specified nonempty set $S$ let $\mathcal E_S$ be the event that it is the *exact* set of marks. Freeze all links except the prescribed list in those rectangles, now allowed to vary. Write $r$ for the number on this list. If any other rectangle is marked, $\mathcal E_S$ is impossible. Otherwise the repaired reference with all $r$ prescribed values has no marks, and its Pfaffian $p_{\rm ref}$ is strictly positive and equals its clipped weight by the original angular good-event gap. On every such exterior, for arbitrary choices on the $r$ links,
$$
 (C_b\beta)^{-Cr}\,p_{\rm ref}
 \le H_a\le (C_b\beta)^{Cr}\,p_{\rm ref}.                            \tag{2}
$$
Each link change perturbs $D_m$ on at most its two endpoint blocks, so its rank cost is at most 24. Singular-value interlacing bounds the change of the counting function by $24r$. Integrate against the monotone clipped logarithm on $[a,9]$ and divide by two for the paired multiplicity. The total oscillation of this logarithm is $\log(9/a)$, which proves (2).

The [single-link negative-moment proof, §5][inverse] applies on these $r$ links, at the specified reference values rather than at the global identity. For $0<z_0<1/4$,
$$
 \int |p|^{-z_0}\,dU_{\rm list}\ \le C_{z_0}^{r}\,p_{\rm ref}^{-z_0}.
$$
Indeed left translation moves the reference to identity on each link. The two adjoint spin factors make the Pfaffian of degree at most two in each adjoint rotation, unchanged by multiplying on the left by a fixed rotation. Its restriction to each Euler angle has trigonometric degree at most two. Factoring out its Laurent monomial leaves at most four roots. The single-angle inverse moment relative to the value at zero is bounded by Hölder and the integrability of an angular distance to power $-4z_0$. Iterate with the Haar Euler density bounded by a constant times product circle measure. The Wilson weight is retained in the next step: its conditional density on the $r$ links relative to probability Haar is at most $(C\beta)^{Cr}$. In fact a product of radius $1/\beta$ Haar balls about a maximum of the Wilson weight has measure at least $(c/\beta)^{3r}$. Changing the $r$ links in those balls alters the exponent by at most $Cr$ since each link meets six plaquettes. This lower bound for the normalizing integral proves the conditional-density bound for arbitrary frozen links.

Using (2) in the numerator and denominator of the conditional clipped expectation, the reference factors cancel. Integration over the frozen exterior yields
$$
 \mathbb E_{\rm clip}[(H_a/|p|)^{z_0}\mathbf1_{\mathcal E_S}]
 \le \exp(C_{b,z_0}v\log(2+\beta)/\beta).                              \tag{3}
$$
On the other hand $\nu_{\rm clip}(\mathcal E_S)\le C_b e^{-c_b v}$. Indeed the [all-degree bound](all_period_clipped_normalization.md) gives $H_a/p_{\rm aux}\le e^{C_b v/\beta}$ on this exact set; the positive auxiliary probability that every rectangle in $S$ is marked is at most $e^{-c_b'v}$, and the partition ratio is bounded. Fix $z<z_0<1/4$. Interpolating (3) with this probability by Hölder gives $\mathbb E_{\rm clip}[(H_a/|p|)^z\mathbf1_{\mathcal E_S}]\le e^{-c_{b,z}v}$ for large $N$. Summing over all nonempty sets costs at most
$$
 \prod_{B\,\mathrm{angular\ rectangles}}(1+e^{-c_{b,z}|B|})-1
 \le C_{b,z}e^{-c_{b,z}'\beta^2},
$$
since each volume $|B|\ge c\beta^2$ and the number of rectangles is at most $N^4=e^\beta$. On the empty set $H_a=|p|$. This proves the first estimate in (1). Multiplying by $Z_{\rm clip}/Z_{\rm abs}=1+O(e^{-c_b\beta^2})$ gives the second.

## Consequences on the original measure

For $2j$ orthonormal physical source rows, let $F_j$ be the supremum of the absolute undivided cofactor over their frame, with $F_0=|p|$. The ratio in (1) is exactly $\max_j a^j F_j/|p|$. Thus (1) controls all degrees, with field-dependent frames, in genuine $L^{1+z}(\nu_{\rm abs})$ uniformly. It also returns the terminal-source result of the [odd-period hierarchy](all_period_clipped_normalization.md) in this same physical norm: divide the fieldwise sums of absolute blades in (4)–(5) of [the source proof](physical_clipped_source_locality.md) by $|p|$ and take the norm using (1). The indicated convergence holds in $L^{1+z}$, including unscaled fixed marks on $N=3^{6j}$.

For any measurable $D$, Hölder applied to $d\nu_{\rm clip}/d\nu_{\rm abs}$ gives
$$
 \nu_{\rm abs}(D)\ge (1+C_{b,z}e^{-c_{b,z}\beta^2})^{-1/z}
                      \nu_{\rm clip}(D)^{1+1/z}.                      \tag{4}
$$
In particular the [single-pair event at time $N/3$](physical_clock_signed_low_overlap.md) has actual physical absolute probability at least $c_{b,z}[c_b p_\pm(t)/\beta]^{1+1/z}$ on the whole angular running interval of that theorem. Here $p_\pm(t)$ are the two original temporal-spin readings, treated separately. The event retains its two-end overlap threshold and energy restriction. This controls a genuinely signed integrated row and the absolute probability of the corresponding singular-pair event. The signed two-history mixed numerator at the fixed negative endpoint still has a separate sign obligation.

There is also an explicit deep tail of the actual singular spectrum. For $y>0$ let $N_{ae^{-y}}$ count singular pairs at most $ae^{-y}$. On $N_{ae^{-y}}\ge k\ge1$ the ratio $|p|/H_a$ is at most $e^{-ky}$, and at least one angular rectangle is marked (the case $H_a=p$ at positive mass has an empty event). The exceptional part in the proof of (1) gives
$$
 \nu_{\rm abs}(N_{ae^{-y}}\ge k)\le C_{b,z}\exp[-c_{b,z}\beta^2-(1+z)ky].
$$
For every fixed $0<r<5/4$, choose $z<1/4$ with $r<1+z$. Integration over $y$ yields $\mathbb E_{\rm abs}[\sigma_{\min}^{-r}\mathbf1_{\sigma_{\min}<a}]\le C_{b,r}a^{-r}e^{-c_{b,r}\beta^2}$ and $\mathbb E_{\rm abs}\sigma_{\min}^{-r}\le a^{-r}(1+C_{b,r}e^{-c_{b,r}\beta^2})$. This controls the inverse floor throughout the stated angular interval.

## Compatible subpole periods and conditioning on the clover links

On the compatible tori of the [strict subpole theorem][subpole], the fixed-$z$ estimates (1) and (4) hold for every fixed $0<b<b_{\rm pole}$ and $-b/\beta\le m\le0$, with the threshold $a=c_b/\beta$ of that theorem. Here $b_{\rm pole}$ is its one-loop Wilson mass coefficient, and a box side in $[\sqrt\beta,2\sqrt\beta]$ divides $N$ with even quotient. Its mark uses the Neumann form $W_{\rm box}+\lambda D_{0,{\rm int}}^\dagger D_{0,{\rm int}}$ at a threshold $b_1/\beta$, $b_1>b$. The repair just proved forces $W_{\rm box}>b_1/\beta$ by decreasing the constant in $k$. The remaining square is nonnegative. Every mark in $S$ is removed and no other box is affected. The donor's (3) bounds $H_a$ by the positive lifted weight. On the unmarked field $H_a=p>0$. In the donor's all-antiperiodic reflection calculation, imposing every mark in $S$ replaces the corresponding local factors $1+Y_1-Y_0$ by $Y_1$. Its (4) bounds the expansion on the other boxes by $q^{|S|}(1+2q)^{M-|S|}$ in physical all-antiperiodic vacuum units, where $M$ is the box count and $q=e^{-c|B|}$. The donor's uniform lifted log comparison across seams costs a bounded factor independently of $S$. This gives the requisite $C e^{-cv}$ bound on each exact set in the original thermal geometry. The sparse-link moment proof applies verbatim. In particular on these periods the terminal source convergence in genuine $L^{1+z}$ extends up to every strict coefficient below $b_{\rm pole}$. This transfer uses the donor's actual cutoff and does not identify a critical trajectory.

For all periods there is also a conditional form. Fix all temporal links and all spatial links on any fixed finite number of time slices, with any assigned values. Use $0<b<4803/10000$, $-b/\beta\le m\le0$ and the [conditional angular forest][conditional]. Its positive auxiliary law has the joint box bound with constants uniform in the assignments; its conditional signed partition is strictly positive. The zero-tilt bordered argument giving (1) of the preceding normalization note is fieldwise, so it applies to this conditional measure with its own partition. In each smaller box choose the spatial repair squares on a time slice outside the prescribed ones, possible since $k\to\infty$. No temporal link changes. The conditional Wilson density in the remaining $r$ variables has the same local bound as above, and the rank estimate and degree-two angular inverse moment also hold for these fixed data. Thus (1) and (4) hold with the respective **conditional** absolute and clipped probabilities and a threshold $c_b/\beta$ chosen for this interval. In particular all fundamental leaves of a fixed collection of Ward clovers, including the adjacent slices of the electric leaves, can be held fixed. The growing-order conclusion below concerns the unconditional nonnegative-mass measures.

## The massless and nonnegative measures have a growing moment order

At $m\ge0$ the physical Pfaffian is nonnegative by mass continuation. In this case, with $c_b$ decreased once if needed, there are constants $\kappa,c,C>0$ independent of $N,m$ such that
$$
 \mathbb E_{\rm clip}(H_a/p)^{\kappa\beta^2}\le1+C e^{-c\beta^2},
 \qquad
 \mathbb E_{\rm abs}(H_a/p)^{1+\kappa\beta^2}\le1+C e^{-c\beta^2}.       \tag{5}
$$
In particular the all-degree weighted maximum of the genuine vacuum-divided source has bounded second moment at $m=0$. If $m\ge c_b/\beta$ then $H_a=p$ identically, so take $a=c_b/\beta\le (77/100)/(4\beta)$ in the proof.

Write $W=\operatorname{Re}D_0$ and let $P$ project onto the $v$ marked sites. Dropping bonds between angular rectangles gives $W\succeq d(I-P)$, $d=(77/100)/\beta$. For $0<y\le a$ let $\Pi$ be the right singular projection of $D_m$ up to $y$, with full rank $n$. On that space the quadratic form of $W$ is at most $y$, since $\operatorname{Re}D_m=m+W$ and $m\ge0$. Thus $\|P\Pi\|_{\rm HS}^2\ge3n/4$. With $F=\mathbf1_{W\le16y}$ one has $\|(I-F)\Pi\|_{\rm HS}^2\le n/16$. Since $\|P\Pi\|_{\rm HS}\le\|PF\|_{\rm HS}+\|(I-F)\Pi\|_{\rm HS}$, scalar [heat domination][heat] on the periodic torus gives
$$
 N_y\le n\le C\operatorname{Tr}(PFP)\le C v(y+N^{-2})^2 .             \tag{6}
$$
The heat bound follows by evaluating at time $(16y+N^{-2})^{-1}$ and multiplying the four one-dimensional Gaussian Fourier bounds. Spin and color have fixed multiplicity.

We need the very small singular values on the exceptional fields as well. For $x\ll V^{-1}$ a field with $\sigma_{\min}\le x$ has $\lambda_{\min}(W)\le x$. Choose a real, normalized lowest mode in one spin copy of this real covariant operator. Its site norms $f$ have scalar energy at most $x$. The mean-zero periodic scalar Green diagonal is bounded, by the same four-dimensional mode count as for the open rectangle. Thus $\max f-\min f\le C\sqrt x$. Since $\max f\ge V^{-1/2}$, every site norm is at least $V^{-1/2}/2$ for $Vx$ small enough. Tile by disjoint $3^4$ boxes and in each use the two four-link spatial loops of the repair, using eight distinct links. Their holonomies must both move the root's unit vector by at most $\delta=C\sqrt{Vx}$. This follows by telescoping each loop and using the total energy $x$. Under product link Haar these are two independent Haar rotations per box, independent across all boxes. If either rotation has principal angle below $\sqrt\delta$, the probability is $O(\delta^{3/2})$ by the $SO(3)$ Haar angle density. Otherwise each axis is within $C\sqrt\delta$ of the common invariant line: a rotation of angle $\theta$ moves a unit vector by $2\sin(\theta/2)$ times its distance from the rotation axis. The two independent uniform axes must therefore be within $C\sqrt\delta$ of one another up to orientation, a spherical-cap event of probability $O(\delta)$. The probability of the necessary event on the full lattice is at most $(C\sqrt{Vx})^{V/81}$.

The density of the clipped measure relative to Haar is bounded by $e^{CV\log(2+\beta)}$ since $H_a\le9^{6V}$ and the tree restriction gives $Z_{\rm clip}\ge Z_m\ge e^{-CV}Z_{\rm g}\ge e^{-CV\log(2+\beta)}$. Choose a fixed large $K$ and put $x_*=\beta^{-K}/V$. It follows for $0<r\le1$ that
$$
 \nu_{\rm clip}(\sigma_{\min}\le r x_*)\le e^{-cV\log(2+\beta)}r^{V/162}.
$$
Tail integration gives $\mathbb E_{\rm clip}\max(1,x_*/\sigma_{\min})^q\le1+C e^{-cV\log(2+\beta)}$ for $0<q\le V/324$. No fieldwise positive lower bound on $\sigma_{\min}$ at zero bare mass is used.

Finally $\log(H_a/p)=\int_0^a N_y\,dy/y$ almost surely. By (6) its portion above $x_*$ is at most $Cv[a^2+N^{-4}\log(a/x_*)]\le Cv/\beta^2$. Below $x_*$ at most $CN^{-4}v\le C$ pairs can occur by (6); this part costs $C\log^+(x_*/\sigma_{\min})$. The exact marked-set bound gives $\mathbb E_{\rm clip}[\mathbf1_{v>0}e^{c'v}]\le C e^{-c''\beta^2}$ for small $c'>0$. For $q=\kappa\beta^2$ choose $\kappa$ sufficiently small that twice the coefficient of $v$ in $q\log(H_a/p)$ is less than $c'$. Also $2Cq\le V/324$ eventually. Cauchy–Schwarz on the marked event, followed by $H_a/p=1$ off it, proves (5). In the event comparison (4) the exponent $1+1/z$ can now be replaced by $1+1/(\kappa\beta^2)$ for nonnegative masses, with the corresponding partition-error factor.

[Exact replay](check_physical_clock_signed_low_overlap.py). Distinct OpenAI Codex AI reviewer `transfer_review` contributed the conditional rank and probability transfer and verified the sparse two-loop repair, its seam and boundary conditions, and the interpolation.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323
[nov]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323/n1/research/wilson_spin_winding/README.md#5-the-two-ends-of-the-small-singular-value-integral

[heat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323/n1/research/wilson_spin_winding/count_review.md

[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[conditional]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/conditional_angular_forest.md
