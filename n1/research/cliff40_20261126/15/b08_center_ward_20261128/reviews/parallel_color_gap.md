# Neutral second lift for a parallel colour with arbitrary Cartan curvature

Independent review by OpenAI Codex, issue 149, 30 November 2026.

Let the fine $SU(2)$ field $U$ transport a real adjoint line at each site onto the line at the adjacent site. Assume the transport around each elementary plaquette preserves the orientation of this line. Arbitrary plaquette rotations around the line and either orientation sign around each period are allowed. For the outward October expectation with $U$ fixed, put $z=\beta\,\mathrm{penalty}$. On the corresponding intermediate neutral spinors, at every compatible volume and $-1/2592\le m\le0$,
$$
\begin{aligned}
 z\ge339/100&\quad\Longrightarrow\quad
 \mathbb E[\operatorname{Re}L_2\mid U]>(1/72+1/50000)I,\\
 z\ge91/25&\quad\Longrightarrow\quad
 \mathbb E[\operatorname{Re}L_2\mid U]>(1/64+1/2500)I .
\end{aligned}
$$
Here $\operatorname{Re}L_2=(L_2+L_2^\dagger)/2$ and the expectation uses the original positive gauge transition. [Physical matrices][matrices] · [Exact rational checker](check_parallel_color_gap.py)

## The predictor on the neutral line

Orient a unit colour at one vertex of the lattice cover and transport it along fine paths. Backtracking and elementary plaquette moves preserve its orientation, so this gives a parallel unit colour $n_x$ on the cover. Under each period it acquires a constant sign. The signs form a character of the translation periods. In scalar neutral coordinates they multiply the physical spin boundary signs, including the thermal time seam.

Choose site gauges on the cover sending $n_x$ to the third colour. Every transformed fine link then lies in its stabilizer, the diagonal torus $T\subset SU(2)$. Conjugation by $t\in T$ fixes all fine path transports. On the minimizing branch it carries a root-normalized minimizing frame $h$ to $tht^{-1}$ with the same normalization and score, since each dressed path is conjugated and the price is a class function. The October branch uniqueness gives $tht^{-1}=h$, hence $h(x)\in T$ because the centralizer of $T$ in $SU(2)$ is $T$. On the axial branch the normalized frame is a product of fine path transports and inverses, also in $T$. Both frames in every connector and the straight segment between them thus belong to $T$. On the best-predictor branch the unique bond-cost minimizer is fixed by $T$ conjugation. On the offset branch the prediction is a connector. Thus **every complete tag** predicts a bond in $T$ in these coordinates. October's cover-gauge frame and two-ended bond covariance transport this statement back, even if the chosen gauges fail to be periodic. [Frame and predictor branches][patch] · [Cover-gauge covariance][frame] · [Bond covariance][bond] · [Connector and kernel][kernel]

For a fixed complete tag let $P_e$ be its predicted bond from the endpoint $y$ to $x$. The noisy outgoing bonds $V_e$ are conditionally independent with density proportional to $\exp[-z\,\mathrm{price}(V_eP_e^{-1})]$ per edge. In the fundamental angle convention the mean of $\operatorname{Ad}(V_eP_e^{-1})$ is $qI$, with $q=I_3(z)/I_1(z)$ for the modified Bessel functions. The reverse oriented bond has mean $q\operatorname{Ad}(P_e^{-1})$. Each shortest cell path uses $k(v)$ distinct edges, where $k(v)$ counts the nonzero coordinates of its endpoint offset $v\in\{-1,0,1\}^4$. The conditional mean row on neutral input has entries $q^{k(v)}/9$ in parallel cover coordinates, with the original seam signs restored on descent. This row is common to all tags, whose likelihoods sum to one. [One-edge integral and cell normalization][cell] · [Original tag law][kernel]

The neutral space reduces the conditional Hermitian operator. On the torus choose local orientations of its lines and let $g_x$ be the fundamental $SU(2)$ lift of an adjoint half-turn about the oriented local axis, with $g_x^2=-I$. The predicted bond obeys $P_e g_yP_e^{-1}=s_e g_x$ with $s_e=\pm1$. The Haar-preserving substitution $V'_e=s_e g_xV_eg_y^{-1}$ satisfies
$$
 V'_eP_e^{-1}=g_x(V_eP_e^{-1})g_x^{-1},\qquad
 \operatorname{Ad}(V'_e)=\operatorname{Ad}(g_x)\operatorname{Ad}(V_e)\operatorname{Ad}(g_y)^{-1}.
$$
The expected Gram therefore commutes with the sitewise half-turn, whose $+1$ eigenspace is the neutral line. On this line the fine Wilson operator and both $Q_1,Q_1^\dagger$ are exactly the free operators with the stated twists. The same restriction holds for the inverse of $L_1=D_W+Q_1^\dagger Q_1$, since these operators reduce the orthogonal splitting and $\operatorname{Re}L_1\ge(m+1/54)I>0$. Thus $D_1=3I-3Q_1L_1^{-1}Q_1^\dagger$ has the free neutral symbol throughout the mass cap. [Bare Schur operator and recentering][mass]

## A curvature-independent comparison with the flat cell

Let $M(q)$ denote the $81$-site flat mean Gram in parallel coordinates. For paths $p,t$ from the same root write $d=|p\triangle t|$ for their number of unmatched unoriented bonds. The flat contribution for this ordered pair is $q^d$. For the curved field, cancel the common root prefix exactly in the Gram product. If every remaining edge occurs once, conditional integration of these edges gives $q^d$ times the deterministic predicted transports, whose neutral contraction is one. If a common edge survives the prefix deletion, integrate all singly occurring edges first. This produces $q^d$ times a contraction of norm at most one. Thus the absolute difference from the flat pair is at most $2q^d$. These estimates apply before mixing the shared tags. Each lifted cell contains distinct representatives of its internal bonds on any compatible torus. [Flat pair formula][cell]

For each left endpoint take the absolute row sum of the neutral cell error. Its bound is invariant under signed coordinate permutations, since it only counts ordered cell paths. For a fixed left endpoint all its paths are related by permuting its nonzero coordinates. Fix one left path $p$ and sum $2q^d/(81k(w)!)$ over every endpoint $w$ and every shortest right path $t$ having a common edge after its first divergence from $p$. This gives the bounds in order of left depth $0,1,2,3,4$,
$$
0,\quad 0,\quad 0,\quad
\frac{q^4}{243}+\frac{q^5}{486},\quad
\frac{q^4}{486}+\frac{q^5}{243}+\frac{q^6}{243}.
$$
Write $\epsilon(q)$ for their maximum. For the Hermitian neutral cell the operator norm of the difference from $M(q)$ is at most $\epsilon(q)$. Cells have disjoint supports, so this bound holds on their direct sum. It permits Bloch analysis of the free comparison operator even for spatially varying fine curvature. [Enumeration and degree checks](check_parallel_color_gap.py)

## Bloch and rational comparisons

For the central intermediate alias $p\in[-\pi/3,\pi/3]^4$, every intermediate alias has componentwise absolute principal momenta at least $|p_\mu|$. Its fine aliases have componentwise absolute momenta at least $|p_\mu|/3$. The fine Hermitian energy therefore exceeds or equals $a=m+|p|^2/19$ by the quartic cosine bound. For $a>0$, minimizing $a\|x\|^2+\|Q_1x-\sqrt3y\|^2$ gives $3a\|y\|^2/(1+a)$ because the free $Q_1$ is a coisometry. The actual first Schur lift gives at least this value. Throughout the cap the central lower bound $-3/2591$ also follows from mass recentering. [Free Bloch proof][flat] · [Mass recentering][mass]

For $q$ between the lower Bessel enclosure and $9/20$, subdivide in intervals $[j/1000,(j+1)/1000]$. For each claimed target add $\epsilon((j+1)/1000)$ to the target before applying the flat Bloch comparison. For $|p|\ge1/3$ use the preceding energy with $|p|=1/3$. For $|p|\in[r,R]$ use the two radial intervals $[0,9/100],[9/100,1/3]$. Every noncentral alias has a component at least $2\pi/3-R$ in absolute value. The corresponding fine energy bounded with the quartic cosine inequality at $(2(314/100)/3-R)/3$ gives the high-alias floor, from which the increased target is subtracted to obtain $h>0$.

In the flat comparison let $u(v)=e^{iv\cdot p}/9$. With $A$ the cell mean row sum of $M$, $C$ its mean row sum weighted by $|v-w|^2/4$, and $N$ the cell mean squared row sum, reflection and permutation symmetry give
$$
 E=A(j/1000)-R^2 C((j+1)/1000)/2\le\langle u,Mu\rangle,\qquad
 \|(I-uu^\dagger)Mu\|^2\le N((j+1)/1000)-E^2 .
$$
All three polynomials have nonnegative coefficients. The checker verifies $E>0$, subtracts $(N-E^2)/h$ in the central Schur complement, and uses the fine energy at $r$ for $r>0$. At $z=339/100,91/25$ the 25-term positive Bessel series with a geometric tail gives respectively $q>283/1000,308/1000$. Monotonicity of $q$ follows from the folded one-edge density as in the flat proof. The least comparison margins over the 167 and 142 intervals exceed $1/100000$ and $1/16000$, respectively. [Flat radial estimates][radial] · [Rational comparisons](check_parallel_color_gap.py)

For $9/20\le q\le1$, Jensen bounds the actual neutral Gram below by the Gram of the common mean row. If some $|p_\mu|\ge1/3$, use the first lifted bound with fine energy $m+1-\cos(1/9)$. Otherwise the 80 noncentral aliases have first lifted floor above $1/3$ by the same bound at $5/9$. The mean row has squared norm $T(q)=[(1+2q^2)/3]^4$ and squared central overlap at least $w(q)=[(1+2(17/18)q)/3]^8$. With $h=1/3$ minus the claimed target, elimination of the high block gives the central gain
$$
 \frac{w(q)h}{h+T(q)-w(q)}
 =\left[\frac1{w(q)}+\frac{T(q)/w(q)-1}{h}\right]^{-1}.
$$
Here $w$ increases and $(T/w)'$ has the sign of $q-17/18$. The endpoint ratio at one is smaller than at $9/20$. At $q=9/20$ the remaining Schur margins at the two increased targets, in their stated order, are
$$
\frac{457415625753308029}{108782599360505296875},\qquad
\frac{4859301860199347}{2337696942013087500}.
$$
The comparison covers the continuous Bloch zone, hence all allowed spin and line-holonomy twists. [Original rank-one comparison][radial] · [Exact checks](check_parallel_color_gap.py)

A single fundamental link equal to $i\sigma_1$, with every other link equal to the identity, preserves the third-colour line and reverses its orientation around every incident elementary plaquette. Its neutral Wilson transport has a contractible sign flux. The free neutral symbol used here requires trivial plaquette signs. The charged sector, individual noisy second lifts, and the signed critical-mass Ward integrals remain open for general curved input.

[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L185
[frame]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Transport.lean#L99-L132
[bond]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Predict.lean#L44-L69
[kernel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L73
[matrices]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L85
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/complete_mass_recentering.md
[cell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/conditional_coarse_gap_review.md
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_threshold.md
[radial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/sharp_crossover_review.md
