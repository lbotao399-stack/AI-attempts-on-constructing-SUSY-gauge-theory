# The bare Pfaffian and the physical Ward rows at prescribed October holonomies

Issues [112][issue112] and [149][issue149], task 27, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex, calculation from `42fe0d50040bdbb8381a1a4dd25b5e28e6ea1f45` and the [reviewed fine angular estimates][angular] at `375d6163f41b28920b69e719b300b5aaa38eb3a5`. Use the physical fine thermal torus of side $N=9n$, $\beta=4\log N/K$ at fixed $K>0$, and two original ratio-three October gauge kernels with fixed allowed patch data. Prescribe every rooted final temporal product at a tuple $T\in SU(2)^{n^3}$. Integrate all other final degrees of freedom. The bare physical Majorana insertion depends only on the fine field. There is no intermediate fermion clamp in its vacuum.

For $u=77/100$, fix $0<b<u$ and $0\le\rho_N\to0$. There is a constant $\epsilon>0$ such that, uniformly for first stiffness $z_1\ge0$ finite, second stiffness $0\le z_2\le\epsilon n\sqrt\beta$, masses $-b/\beta\le m\le\rho_N$, and every $T$, the original **signed** vacuum density $Z_m(T)$ is positive eventually. Under the corresponding absolute bare Pfaffian probability,
$$
 \Pr_{|\operatorname{Pf}(CD_W)|,T}
       \bigl(\operatorname{Pf}(CD_W)/\operatorname{Pf}(C)<0\bigr)
 \le C e^{-c\beta^2}.                                                     \tag{1}
$$
Here $D_W$ is the fine Wilson operator, $C$ its site charge, and orientation is the original charge normalization. The constants and onset may depend on the fixed patch choices, the mass margin and $K$.

**Conditional angular boxes.** The [four-dimensional fine estimate][angular] uses open Neumann rectangles of sides in $[L,2L]$, with $L$ a fixed small multiple of $\sqrt\beta$, rounded down. A rectangle is defective when its covariant Wilson half-Laplacian has a mode below $d=u/\beta$ in the original angular test. Write $v_B$ for its site count. Under the positive adaptive auxiliary law, with the fine mass bonus $d$ on each site of every defective rectangle, its conditional probability at fixed exterior fine bonds is at most $e^{-c_*v_B}$ for sufficiently large $N$. The rectangle's flag uses only internal bonds. The [forced-to-adaptive comparison][conditional] has uniform exterior constants. Fix one auxiliary coercivity parameter strictly between zero and $1-b/u$ for this estimate. The adaptive matrix and its flags are independent of the later temporal tilt. The [reweighted angular test][angular] leaves a strict negative exponent at $u=77/100$ after all its later tests are integrated.

Use independent uniforms to sample the first site tags and the first conditional bond tags in that order. Realize each intermediate bond by its actual tagged predictor times a fresh central increment at stiffness $z_1$. Sample the second site and conditional bond tags with a second family of independent uniforms. Their joint seed law is independent of the fine field. With the seeds held fixed, changing the internal fine bonds of one rectangle can change the intermediate links, second tags and predicted final edges only inside a fixed enlargement of that rectangle in fine coordinates. This uses the two finite frame patches and the finite connectors. An endpoint frame shared by several bonds uses the same site seed throughout. The number of final temporal cycles meeting the transverse projection is bounded by $C_J L^3$, including at seams, where $C_J$ depends only on the fixed geometry.

Conditional on those seeds the likelihood of $T$ is the product of the [translated $n$-bond bridge densities](observed_temporal_holonomies.md). For two fine inputs agreeing off the rectangle all unaffected factors cancel in their ratio. On each remaining cycle the ratio is at most $\exp[\pi^2 z_2/(2n)]$, uniformly over the prescribed and predicted products. Integrating this pointwise comparison in the **same** seeds bounds the oscillation of the logarithm of the fine-field likelihood by $C_J\pi^2L^3 z_2/(2n)$. It applies even across changes of predictor branch. For the stated range choose $\epsilon$ so that this quantity is at most $c_*L^4/2$ eventually, using $\liminf L/\sqrt\beta>0$. Thus in the observed adaptive probability the conditional defect cost is at most $e^{-c_*v_B/2}$. A strict small constant at the upper endpoint suffices. This comparison uses no global lower bound on the density of $T$.

**Removing the auxiliary bonuses.** Other rectangle flags are exterior measurable when one rectangle's internal bonds vary. Iterating the preceding conditional bound controls any prescribed set of defects by the product of its individual bounds. Write $v$ for the total number of marked sites and $\mathbb E_{\rm aux,T}$ for expectation in the normalized observed auxiliary vacuum. For any fixed $H>0$, expand the product of $1+(e^{Hdv_B}-1)1_{B\,\mathrm{defective}}$ and apply the union bound to the constant term on $v>0$. With $v_B\ge L^4$ and at most $N^4$ boxes this gives
$$
 \mathbb E_{\rm aux,T}[1_{v>0}e^{Hdv}]
 \le \sum_{B\;\mathrm{boxes}}e^{-c_*v_B/2}
  +\exp\!\left[\sum_{B\;\mathrm{boxes}}e^{-c_*v_B/2}
                       (e^{Hdv_B}-1)\right]-1
 \le C_H e^{-c_H\beta^2}.                                                \tag{2}
$$
Indeed $Hd<c_*/4$ eventually and $4\log N=K\beta$. On $v=0$ the physical and positive auxiliary bodies coincide and $\operatorname{Re}D_W\ge(m+d)I>0$. Their normalized Pfaffians then have positive orientation by increasing the real mass. On $v>0$ the absolute original body divided by the positive auxiliary body is bounded by $e^{Hdv}$ from the [undivided determinant estimate][border]. This gives $Z_m(T)/Z_{\rm aux}(T)=1+O(e^{-c\beta^2})$, $Z_{\rm abs}(T)/Z_m(T)=1+O(e^{-c\beta^2})$ and (1). Each density here is evaluated at the same tuple.

**Physical Ward insertions.** For a source and sink on fine time sheets at periodic distance $t$, the absolute undivided two-row cofactor divided by the positive auxiliary body is fieldwise bounded by
$$
 C_{\theta,\eta}\beta\exp[-\alpha t+H_{\theta,\eta}dv],
 \qquad
 e^\alpha=1+m+[(1-\theta)u-\eta]/\beta ,
$$
for unit rows, $\theta,\eta>0$ fixed with $(1-\theta)u-\eta>b$. The [bordered determinant, equation (4)][border] keeps the temporal exponential also on $v>0$ and extends through singularities of the fine matrix. Multiply by the same observation likelihood before integration and use (2). The exact four-leaf clovers, the fixed spatial point and full sink sum, the finite spin sums and each of the two centered neighbors cost only a polynomial in $N,\beta$. Its logarithm times $\beta/N$ vanishes. This argument does not translate a point source in an inhomogeneous prescribed field.

With $P$ the original undivided two-history numerator and $\widehat\delta$ the fitting determinant, integrate both physical histories independently with tuples $T_1,T_2$ and their own signed vacua. For either mark the same upper bound holds even upon taking its modulus **before integration**, by expanding the two ordered products and bounding each absolute one-history row. At $t=N/3$, letting $N$ tend to infinity before $\theta,\eta$ decrease to zero gives
$$
 \limsup_{N\to\infty}\ \sup_{T_1,T_2}\ \frac{\beta}{N}
 \log\!\left(\frac{|P(T_1,T_2)|+|\widehat\delta(T_1,T_2)|}
                   {Z_m(T_1)Z_m(T_2)}\right)
 \le
 \begin{cases}
   -29/150,&m=-12/(25\beta),\\
   -5/6,&m=+12/(25\beta).
 \end{cases}                                                              \tag{3}
$$
Choose $b\ge12/25$ in the first case and $\rho_N\ge12/(25\beta)$ in the second. The two exponents are $-2(77/100\mp12/25)/3$. For each fixed admissible $\theta,\eta$, restricting either history to $v>0$ in the two-row product gives the bound $C N^q\beta^q\exp[-2\alpha t-c\beta^2]$ in the same signed-vacuum units, for a fixed finite $q$, by (2) on that history. Thus the two-row decay is retained when discarding defective configurations. The missing B08 sign is a lower margin for the signed electric and magnetic combination. Equation (3) bounds its absolute size.

**An arbitrary terminal depth, including a complete prescribed connection.** Take any admissible number $j\ge1$ of successive October steps with bounded patch orders and uniformly bounded connector lengths in each step's own lattice units. Write $s=3^j$ for the blocking scale and $n_j=N/s$ for the terminal side. Use fresh independent increments at all $j-1$ earlier transitions, with their original finite stiffnesses, and fresh uniforms for all tags through step $j$. The final noises are integrated or prescribed as above. If each step enlarges the fine-coordinate dependence radius by at most $A_J$ times the spacing at its input, the total enlargement is at most $A_J(1+3+\cdots+3^{j-1})=A_J(s-1)/2$. This bound includes every incident edge of a changed shared frame. Enlarge $A_J$ by one local edge if a bond is indexed by its starting site. Projecting the enlarged fine box onto a terminal axis gives at most $C_J(1+L/s)$ possible coordinates, since the terminal spacing is $s$. Periodic projection can only decrease this count. Consequently the same local loss is bounded, respectively, by
$$
 C_J(1+L/s)^3\frac{\pi^2 z_j}{2n_j}
 \quad\hbox{for all terminal temporal products},\qquad
 2 C_J(1+L/s)^4 z_j
 \quad\hbox{for all terminal links}.                                     \tag{4}
$$
Here $z_j$ is the last stiffness. The second bound uses the pointwise log oscillation $2z_j$ of one translated original noise density, with all four orientations counted. For either prescription, when its expression in (4) is at most $c_*L^4/2$, equations (1)–(3) hold uniformly in $j$ and in every assigned value, with that assignment in place of $T$. Near the thermal seam the fine spin signs belong to the Neumann comparison and the genuine gauge kernels still read their periodic link patches. No translation invariance of a terminal assignment enters the estimates.

The [earlier terminal-precision proof](observed_terminal_precision.md) already treats the deep complete-field running-stiffness regime and the [distinct review](observed_terminal_forest_review.md) checks the local comparison. Equation (4) gives the separate cycle cost down to the first two depths, and the explicit stiffness condition at each depth. In particular let $z_j\le C\beta$ for any fixed finite $C$. On full terminal connections, $(1+L/s)^4\le8(1+(L/s)^4)$ implies that the second cost divided by $L^4$ is at most $16 C_J C\beta(L^{-4}+s^{-4})$. Its first term vanishes and the second can be made at most $c_*/4$ by taking $s\ge A(C)\beta^{1/4}$. Hence the density of the **signed physical gauge marginal** is strictly positive at every complete terminal connection on every such admissible lattice, with an $O(e^{-c\beta^2})$ relative difference from the absolute bare density there. The observed Ward exponents (3) still use two independent physical histories, each normalized at its own complete connection.

**Later fermion blocks on these histories.** On the same fine event $v=0$, set $h=m+77/(100\beta)$. For each admissible later ratio-three blocking the [physical Schur substitution](hot36_column_review.md) on a contraction $Q$ sends an incoming floor $h_j$ to $h_{j+1}=3h_j/(1+h_j)$. In fact substituting $x=\sqrt3(D_j+Q^*Q)^{-1}Q^*y$ gives $\operatorname{Re}\langle y,D_{j+1}y\rangle\ge h_j\|x\|^2+\|Qx-\sqrt3 y\|^2\ge 3h_j\|y\|^2/(1+h_j)$. Iteration gives the simultaneous fieldwise bounds
$$
 \operatorname{Re}D_j\succeq \frac{2\cdot3^j h}{2+(3^j-1)h}I,
 \qquad \operatorname{Re}(D_j+Q^*Q)\succeq \frac{2\cdot3^j h}{2+(3^j-1)h}I .
$$
At $m=-12/(25\beta)$ and any admissible depth with $3^j\ge\beta$, the floor is at least $58\beta/(229\beta-29)>1/4$ for sufficiently large $N$. For $m=+12/(25\beta)$ it is at least $10\beta/(13\beta-5)>10/13$. The same exceptional probability $Ce^{-c\beta^2}$ under the bare absolute law covers every depth and all subsequent outgoing link choices together. Conditioning here is precisely the terminal prescription in (1) or (4). Subsequent links may be drawn with any of the allowed October kernels. The forms are the sampled fermion matrices, before taking the logarithm of any integrated coarse density.

[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[conditional]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/conditional_angular_forest.md
[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
[issue112]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[issue149]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149
