# Separated sources for the sampled joint Majorana matrix

Independent AI scope review by OpenAI Codex.

Consider compatible cubic fine thermal tori of side $N$, with the two fixed ratio-three blocks, fixed admissible October patches, final links integrated, $\beta=4\log N/K$ and first-noise stiffness $b\beta$. Fix $b,K>0$ and $k\ge0$, and take $-k/\beta\le m\le0$ at sufficiently large $N$. Write $\mathcal L(m)$ for the original sampled joint matrix at fixed fine and intermediate gauge links. Its mass term acts on the fine slots only. Let $d\nu$ be the Wilson and October gauge factors, including the genuine tags, before inserting the fermion weight. With the same charge normalization throughout, $F_0$ is the absolute joint body, $F_1$ its absolute two-row comass, and $Z_{\rm s}$ the signed partition. The [source theorem][source] gives
$$
 \int F_1\,d\nu\le C\int F_0\,d\nu,\qquad
 Z_{\rm s}\ge c\int F_0\,d\nu>0
$$
uniformly in the running interval. At nonzero body the source coefficient is the body times its evaluation on $\mathcal L(m)^{-1}C_{01}^{-1}$, up to sign. The unitary charge inverse acts on each site. At all fields including zeros the absolute raw two-row coefficient is bounded by $F_1$ for unit rows, by the alternating-form comass and the two-row Gram inequality.

**Two partitions.** A rectangle fails when at least half its final nine-cells fail the original sampled fine-plaquette and tagged-outgoing-noise test. For sides between $R$ and $2R$, $R$ sufficiently large, the [local surgery][tail] bounds its failure probability by $e^{-c_b\beta R^4}$ under either normalized law $F_j\,d\nu/\int F_j\,d\nu$, $j=0,1$. This estimate can be multiplied by a nonnegative exterior observable whose support avoids the enlarged surgery region, including its affected tag neighborhood. It uses the separate augmented one-link polynomial bounds 48 and 24 after physical source deletion. The fine probabilities and the intermediate noise caps are integrated in the order of the [tag calculation][tags].

At mass zero the joint Hermitian part is nonnegative on every rectangle, retaining Neumann fine bonds; where a rectangle passes it is at least $a_0/R^2$ on all its fine and intermediate slots, with $a_0=365991/1152823688$. Fix a sufficiently large integer $R_s$ such that $c_bR_s^4>K$. There are at most $N^4=e^{K\beta}$ rectangles on the fine torus, so the event that any small rectangle fails has probability at most $e^{-c_s\beta}$ under both laws. Write $P$ for the joint-slot projection on the passing small rectangles and $a_s=a_0/R_s^2$. Restoring nonnegative crossing bonds gives $\operatorname{Re}\mathcal L(0)\ge a_sP$, whether or not all small rectangles pass.

The second partition uses
$$
 R_\beta=\left\lfloor\sqrt{\frac{a_0\beta}{8(k+1)}}\right\rfloor .
$$
It need not be nested in the first. At sufficiently large $N$ it meets the local surgery threshold and fits with its collars, since $R_\beta\le N/90$. The event $M$ that any of these larger rectangles fails obeys
$$
 \Pr_j(M)\le N^4e^{-c_b\beta R_\beta^4}\le C e^{-c_k\beta^3},\qquad j=0,1.
$$
On $M^c$, $\operatorname{Re}\mathcal L(0)\ge8(k+1)I/\beta$. Average this inequality with the small-box lower bound; then add $m$ on the fine slots. The full sampled matrix obeys
$$
 \operatorname{Re}\mathcal L(m)\ge(a_s/2)P+(3k+4)I/\beta .
$$
It has the positive charge-normalized orientation there by the accretive homotopy to identity. In particular the absolute-body probability of negative sign is at most $Ce^{-c_k\beta^3}$ on these tori.

**Two distance ranges.** Let $S,T$ be any deterministic fine or intermediate supports. Let $r$ be the minimum periodic face distance between final nine-cells meeting $S$ and $T$. If $r\le\beta$, use the small-box union event. Off that event the entire matrix has Hermitian part at least $a_s I/2$ for large $N$. Weight the rows and columns by an exponential in final-cell distance to $S$. Only the eight fine Wilson hops change, with norm cost at most $8(e^\alpha-1)$ for fixed rate $\alpha>0$. This gives a projected inverse bound $C e^{-\alpha r}$. On the exceptional event integrate $F_1$ against its own law and use the displayed $F_1$ normalization. The resulting $C e^{-c_s\beta}$ is at most $C e^{-c_s r}$ here.

For $r\ge\beta$ use the small-rectangle metric charging one for a good–good face crossing and zero at all other faces. The distance $d$ between the rectangles meeting $S$ and $T$ depends on the sampled fields and tags. The perturbation of $\mathcal L(m)$ by conjugating with $e^{\alpha d(\cdot,S)}$ is supported between good slots; its norm is at most $8(e^\alpha-1)$. Taking this below $a_s/4$ keeps the weighted inverse norm at most $\beta/(3k+4)$ off $M$. Consequently the original projected inverse has norm at most $\beta e^{-\alpha d}/(3k+4)$ there.

The [sampled path estimate][path] gives $\Pr_0(d<r/(64R_s))\le C e^{-c\beta r}$ at $r\ge\beta$ for sufficiently large $N$. Indeed a simple path of length $l\ge r/(16R_s)$ with cost this small contains at least $l/4$ distinct defective boxes. A fixed fraction have mutually disjoint enlarged surgery regions. Their joint probability is bounded by iterating the exterior estimate, even with the joint absolute Pfaffian weight. The sum over paths and subsets costs at most $2N^4 16^l$ at each $l$. The initial factor permits the endpoint sets to occupy arbitrary fractions of the torus; $N^4=e^{K\beta}$ is absorbed in the exponential for this distance range.

On $M^c$ a cheap path therefore costs at most $C\beta e^{-c\beta r}$ after $F_0$ integration, and the remaining configurations cost at most $C\beta e^{-c r}$. Because $r\ge\beta$, both are bounded by $C'e^{-c' r}$. On $M$, use only the raw polynomial two-row comass:
$$
 \frac{\int_M F_1\,d\nu}{Z_{\rm s}}
 =\Pr_1(M)\frac{\int F_1\,d\nu}{Z_{\rm s}}
 \le C e^{-c_k\beta^3}.
$$
Thus for any deterministic unit source rows $u,v$ supported in $S,T$, the signed-normalized integral of the absolute raw coefficient satisfies
$$
 \frac{\int |\operatorname{Coeff}_{u,v}|\,d\nu}{Z_{\rm s}}
 \le C\big(e^{-c r}+e^{-c_k\beta^3}\big).
$$
The same proof permits the supremum over those two unit rows inside the integral: on the safe event the operator estimate is simultaneous for the full pair of regions and on the exceptional event every evaluation is bounded by $F_1$. No squared inverse is integrated. In particular this controls the first moment of the projected inverse under the absolute body law.

**An odd number of rows on either side.** Fix $j\ge1$ and $2j$ orthonormal joint source rows, split into odd-sized groups supported in $S$ and $T$. For any invertible field write $G=\mathcal L^{-1}C_{01}^{-1}$. Every perfect matching in the Wick Pfaffian contains a pair crossing from one group to the other. Consequently its absolute source coefficient is bounded by
$$
 F_0(2j-1)!!\,\|G\|^{j-1}\|P_T G P_S\| .
$$
Here the double factorial counts pairings of $2j$ labels, and $P_S,P_T$ project onto the specified slots. On small-box success $\|G\|\le C$ and on macro-box success $\|G\|\le\beta/(3k+4)$. For $r\ge\beta$ the resulting $\beta^j$ factors are absorbed by half the separation exponent at fixed $j$. On each failure event use its own normalized raw complementary comass law, $F_j\,d\nu/\int F_j\,d\nu$, and the [source estimate][source] $\int F_j\,d\nu/Z_{\rm s}\le C^j$ at sufficiently large $N$. This yields
$$
 \frac{\int|\operatorname{Coeff}_{2j}|\,d\nu}{Z_{\rm s}}
 \le C_j\big(e^{-c_j r}+e^{-c_j\beta^3}\big).
$$
The odd sizes force a crossing for every pairing. Even sizes allow pairings contained within each side.

**Sharp probability for loss of Schur accretivity.** Fix $k>0$ and $m=-k/\beta$. On a box of $R$ nine-cells per side with a fixed halo, away from the thermal seam, use the fine identity and the period-nine intermediate mismatch with $\cos\theta=-1/8$. The localized charged intermediate trial $y$ has unit norm. With adjoint link tolerance $s$ around its reference fields, the [mass-uniform Schur trial][trial] gives
$$
 \langle y,\operatorname{Re}L_2(m)y\rangle
 \le \frac{3m}{1+m}+C(R^{-2}+s^2).
$$
This is a finite-volume inequality on the full matrix: correcting the tentative fine trial by minus $L_1^{-1}$ times the first-row residual enforces the exact first Schur equation. Its cost is quadratic in that residual by positivity of the shifted joint form. The original mass-cap bound on $\|L_1^{-1}\|$ and $1/(1+m)\le2592/2591$ keep $C$ independent of $m,R,N$ and the exterior. Set $R=\lceil A\sqrt\beta\rceil$, $s=1/R$ and choose $A^2>2C/k$. For sufficiently large $\beta$, $3m/(1+m)\le-3k/\beta$ and the error is $<k/\beta$. The least eigenvalue of $\operatorname{Re}L_2(m)$ is then strictly negative.

For every normalized, nonzero raw comass law $\Pr_j$, including the absolute joint body at $j=0$, the [halo insertion bound][halo] gives this particular halo probability at least
$$
 \exp[-C R^4(1+\beta+b\beta+\log R)]\ge\exp(-C_{b,k}\beta^3).
$$
The normalized second kernel integrates to one, so there is no terminal stiffness in this cost. On the complementary macro-success event above the actual full joint Hermitian part is strictly positive. Substituting the actual fine Schur lift shows $\operatorname{Re}L_2(m)>0$ there. The upper macro-failure estimate applies to every $\Pr_j$ by the degree-uniform comass comparison. On the stated cubic sequence this proves, for all sufficiently large $N$,
$$
 e^{-C_{b,k}\beta^3}\le
 \Pr_j\{\lambda_{\min}(\operatorname{Re}L_2(-k/\beta))<0\}
 \le e^{-c_{b,k}\beta^3}.
$$
A negative direction of the Hermitian part does not determine the oriented Pfaffian. A matching lower bound for the negative Pfaffian probability remains open.

The cubic estimate also applies to rectangular thermal tori when all four final periods admit the growing $R_\beta$ rectangles with their collars and the log of the total volume is $O(\beta)$. Vanishingly short aspect ratios require a separate volume bound: a short axis cannot supply $R_\beta$ distinct physical sites to the exponent. The estimate is for the original sampled two-block joint source, summed over its genuine tag law. It uses every fixed $b>0$ and $k<\infty$ and supplies no nonzero denominator for the B08 mass Ward ratio.

[source]: logarithmic_joint_sources.md
[tail]: logarithmic_joint_tail.md
[tags]: log_sign_surgery_review.md
[path]: massless_joint_exponential_decay.md
[trial]: negative_mass_hermitian_lifshitz_edge.md
[halo]: massless_hermitian_lifshitz_exponent.md
