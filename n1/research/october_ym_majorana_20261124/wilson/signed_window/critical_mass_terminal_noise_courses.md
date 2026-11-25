# A stiffness readout on the last three physical Wilson scales

Take $j\ge2$ original side-three gauge blocks on a cubic fine lattice of side $N=3^j M$, with fixed terminal side $M\ge2$ and fixed physical period. Integrate all outgoing gluinos. Keep the fields $U_{j-2},U_{j-1},U_j$ on the last three lattices, of sides $9M,3M,M$. Suppose $\beta\to\infty$, the penultimate blocking stiffness is at most $C\beta$, and the terminal stiffness divided by $\beta$ tends to $s>0$ in one course and $s'>0$ in another, with $s\ne s'$. There exists a uniformly bounded, gauge-invariant real test on these three physical scales whose conditional expectations, given the entire history through $U_{j-2}$, are **exactly one and zero**, respectively, at every sufficiently large cutoff. It uses no spin variables. For every original signed insertion $Q$ measurable through that earlier history,
$$
 \langle QF\rangle_s=\langle Q\rangle_s,\qquad
 \langle QF\rangle_{s'}=0.
 \tag{1}
$$
The brackets are each course's own original normalization. These equalities also hold before division by either vacuum. There is no restriction on the earlier volume, mass, partition ratio, or number of earlier steps. A nonzero signed vacuum is required when dividing. The unchanged fine Wilson mass and stiffness can in particular be at any putative physical Ward zero.

**A private link in the original path average.** Choose a terminal positive bond directed along the *last* coordinate in the ordering of the [increasing-coordinate forest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md#1-the-paths-and-the-normalized-compact-kernel). For fixed transverse offset, its three possible longitudinal offsets give exactly the same transport. In fact, first follow the transverse root path at the initial cell, then the longitudinal steps to the offset, then the three straight steps, then the reverse longitudinal steps at the other end. The backtracking steps cancel, leaving the same straight three-link segment and the inverse transverse root path at the final cell. The arithmetic quaternion mean $A$ is therefore the uniform average of $27$ transports. The crossing link $v$ from longitudinal position two to three at one fixed transverse offset occurs just once, in one of these $27$ strings. The transverse connectors contain no longitudinal link. Distinct offsets remain distinct on the penultimate torus. With every other penultimate link fixed,
$$
                  A=A_0+L v R/27,\qquad L,R\in SU(2).
$$

Conditional on $U_{j-2}$, the penultimate output links are independent. The density of $v$ against probability Haar is at most $C'(1+\beta)^{3/2}$, uniformly in this conditioning and all other penultimate links. Indeed its noise stiffness $k$ includes the preceding path modulus and hence $0\le k\le C\beta$. The maximum of its density is $e^k/Z(k)\le C''(1+k)^{3/2}$ by the [exact Haar radial integral](critical_mass_october_noise_courses.md). For any center in quaternion space, the normalized Haar mass of its intersection with a Euclidean ball of radius $\epsilon$ is at most $C_0\epsilon^3$. If the intersection is nonempty it lies in a chord ball of radius $2\epsilon$ around a point of the unit sphere, and Haar radial measure is proportional to $\sin^2\theta\,d\theta$. The displayed affine dependence on $v$ thus implies, uniformly in every $U_{j-2}$,
$$
        \Pr\{|A|<x\mid U_{j-2}\}\le C_1(1+\beta)^{3/2}x^3 .
$$
In particular $x=\beta^{-3/4}$ makes the conditional right side tend to zero. The proof also applies with a different penultimate course having the same upper stiffness bound.

**Conditional calibration.** Write $a=|A|$, and let $q$ be the quaternion inner product of $A$ with the terminal output link. The bounded last-two-field test $X=\exp[-\beta(a-q)]$ has conditional mean given the entire penultimate field equal to
$$
 \frac{e^{-(t+\beta)a}Z((t+\beta)a)}{e^{-ta}Z(ta)}
$$
at terminal stiffness $t$. On $a\ge\beta^{-3/4}$ both arguments are bounded below by a positive constant times $\beta^{1/4}$. The Haar radial limit therefore gives uniform convergence to $p_s=(s/(1+s))^{3/2}$ when $t/\beta\to s$. The exceptional bound just proved and $0\le X\le1$ yield
$$
 \sup_{U_{j-2}}\big|\mathbb E_s[X\mid U_{j-2}]-p_s\big|\longrightarrow0,
 \qquad
 \sup_{U_{j-2}}\big|\mathbb E_{s'}[X\mid U_{j-2}]-p_{s'}\big|\longrightarrow0 .
$$
These are explicitly defined conditional *kernel integrals*, available at every input field. They involve the penultimate output links in the $27$ strings and the chosen terminal link. Kernels at unused bonds integrate to one. Their invariance follows by the covariant path transports and Haar invariance at transformed endpoints. Define
$$
 F=
 \frac{X-\mathbb E_{s'}[X\mid U_{j-2}]}
      {\mathbb E_s[X\mid U_{j-2}]-\mathbb E_{s'}[X\mid U_{j-2}]} .
$$
Eventually $\|F\|_\infty\le2/|p_s-p_{s'}|$. Integration in the last two steps gives one and zero identically. This proves (1) for all earlier canonical source coefficients, including at singular fermion matrices, by the original undivided Berezin integral. The same centering uses only the specified blocking schedules; neither conditional kernel integral involves a fine signed density or its vacuum. For a common positive fine law, or for a signed unpinned thermal law whose normalized absolute mass is bounded, the uncalibrated two-field readout $X$ already has limiting means $p_s,p_{s'}$. In particular this holds on the compatible strict-subpole thermal sequences. At unrestricted vanishing masses the calibration proves the three-field equalities without an absolute-mass bound.

**The true gluino pin and prescribed spectator links.** Use the same formula for $F$, now conditioning its two kernel integrals on $U_{j-2}$ and every penultimate link except the private intercell link $v$. The small-ball proof gave its bound under this stronger conditioning, so the denominator still has the same uniform lower bound. The remaining integrations defining the two means involve only $v$ and the single chosen terminal output link. The penultimate noise prediction for $v$ and the $27$ final strings determine the full support of this test.

Every other terminal gauge-edge kernel is independent of $v$. Its forest connectors lie inside the two endpoint cells. Its straight part can cross the chosen boundary link only if it runs in the distinguished direction from that particular initial cell to its positive neighbor, which is the selected coarse edge itself. This holds also for $M=2$, where the two oriented positive bonds traverse different microscopic cell boundaries. The [exact word replay](verify_terminal_private_link.py) checks all forests and spectator bonds on terminal sides two and three. The original $Q_j$ gluino averaging uses solely penultimate forest links internal to each terminal cell, so $Q_{(j)}=Q_j\cdots Q_1$ is independent of $v$ at fixed remaining history. The [exact repeated fermion kernel](../intrinsic/iterated_cycle_body.md) then shows that the terminal zero pin, its scalar normalization, and all complementary coefficients of the original gluino polynomial for fixed terminal fermion sources are independent of $v$ and of the selected outgoing gauge link. The other terminal link values may be integrated, tested, or fixed at arbitrary prescribed values. Their normalized densities appear as fixed factors in the two-link conditional integral. Thus the strengthened calibration acts by one and zero on the respective full unnormalized pinned coefficients, including their genuine scalar partitions, even with all those other gauge links prescribed. It gives (1) after division wherever the respective signed pin partitions are nonzero. The source coefficients may use the other links; an additional chosen multiplier depending on the private link or selected outgoing link need not factor.

The test keeps three successive fields at fixed physical resolutions and integrates a single final output. Positivity with the entire terminal gauge tuple prescribed, and a propagating Ward normalization, still require further estimates.
