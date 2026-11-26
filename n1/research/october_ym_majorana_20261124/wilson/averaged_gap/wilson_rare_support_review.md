# Rare local supports for the sampled second Schur matrix

Independent mathematical scope review by OpenAI Codex, 26 November 2026, for the two-block construction on PR167 at `4554ba9c48940114ffe0a37a03b298b3ee4cf39b`.

Fix finite Wilson stiffness $\beta\ge0$, finite October noise parameter $z=\beta\,\mathrm{penalty}$, and original bare mass $-1/2592\le m<0$. Sample $U$ from the normalized pure Wilson gauge law, then sample $V$ from its exact October transition, summing over all tags. A further outgoing gauge transition, integrated over its whole output, has mass one. Write $L_1=D_W(m;U)+Q_1^\dagger Q_1$ and $L_2=3I-3Q_1L_1^{-1}Q_1^\dagger+Q_2^\dagger Q_2$ for the two lifted matrices. Here $Q_1,Q_2$ are the centered ratio-three averages of all shortest-path adjoint transports, including each spin and thermal seam. The original inequalities give
$$
\|Q_j\|\le1,\quad \operatorname{Re}L_1\ge\alpha I,\quad
\alpha=1/54+m>0,\qquad
\operatorname{Re}L_2\ge g I,\quad g=3m/(1+m).
$$
On growing admissible tori the following joint convergence in probability holds, with $s_{\min}$ the least singular value and $\lambda_{\min}$ the least Hermitian eigenvalue:
$$
s_{\min}(L_2)\longrightarrow 0,\qquad
\lambda_{\min}(\operatorname{Re}L_2)\longrightarrow g .
$$
Both quantities are bounded uniformly by $4+3/\alpha$ in absolute value. They therefore converge also in every finite positive absolute moment of the difference from their stated limits, and in expectation. A strictly positive lower bound on $\mathbb E s_{\min}$ uniform in volume is impossible. For every $p>0$, $\mathbb E[s_{\min}^{-p}]\to\infty$ with the extended-value convention at exact zero. [Matrices, first lift and recentering estimates][pr]

## Two deterministic periodic test pairs

On the infinite lattice take identity fine links, with the intermediate links given by the spatial period-three mismatch in PR167. The induced fine period is nine. For target zero use its mass-dependent angle and the PR167 null spinor $y=D_1^{-1}Q_2^\dagger v$, with $v$ a final constant spinor in either charged color. The reference $D_1$ inverse here is on the finite period fiber. Its finitely many Fourier coefficients periodically extend to the cover. The corresponding fine vector is $x=\sqrt3 L_1^{-1}Q_1^\dagger y$, again evaluated on this finite reference fiber. The periodic pair solves the two local equations
$$
L_1x-\sqrt3Q_1^\dagger y=0,\qquad
-\sqrt3 Q_1x+(3I+Q_2^\dagger Q_2)y=0 .
$$
One may equivalently lift the exact charged PR167 thermal sections through their compensating holonomy on its seam. Each of the four spinors and the two charged colors participates in the original construction. The unused third color remains in the ambient operator. The argument needs just one nonzero $y$. [Exact mass-dependent flat witness][null]

For the edge $g$ use the separate intermediate pattern at $\cos\theta=-1/8$ and a constant charged intermediate spinor $y$. Then $Q_2y=0$ and $Q_1^\dagger y$ is a constant fine spinor. Thus $x=\sqrt3 Q_1^\dagger y/(1+m)$ solves the same first equation, and the second has right hand side $gy$. Both $y$ and $x$ have bounded nonzero periodic cell norms. This Hermitian-edge pattern and the singular-value pattern can occur in different boxes of the same sample. [Exact constant-section cancellation][edge]

Use a spatially aligned union of fine nine-cells of side $R$ periods in each expanding direction, carrying the corresponding fine and intermediate indicator cutoffs. The reference joint matrix has finite range in fine coordinates. Interior rows retain the displayed equations. Only a bounded-thickness boundary layer contributes residuals, with uniformly bounded row and column sums and bounded entries of the periodic test pair. The nonzero reference $y$ has squared norm proportional to the number of periods, so for the cut-off vectors the two residual norms divided by $\|y\|$ are bounded by $C R^{-1/2}$. A fixed halo containing the matrix range of the cut support controls rows immediately outside it as well. The same estimates on these vectors change by at most $C'\delta$ if every relevant fine and intermediate link is within $\delta$ of its reference in adjoint operator norm. This follows by telescoping each of the at most four unitary factors in a path and using bounded row and column counts. Both constants depend only on the chosen mass and reference test pair and the finite interaction range. The complete triples and endpoint cells are retained at the internal cutoff.

For target $q=0$ or $q=g$ write $r_1=L_1x-\sqrt3 Q_1^\dagger y$ and $r_2=-\sqrt3Q_1x+(3I+Q_2^\dagger Q_2-qI)y$. The exact global identity
$$
(L_2-qI)y=r_2+\sqrt3 Q_1 L_1^{-1}r_1
$$
bounds the Schur residual uniformly in the exterior. Thus choose finite $R$ and then $\delta>0$ for each prescribed error $\varepsilon>0$. A successful box implies $s_{\min}(L_2)\le\varepsilon$ for $q=0$, or $g\le\lambda_{\min}(\operatorname{Re}L_2)\le g+\varepsilon$ for $q=g$ by its Rayleigh quotient. No boundary truncation of a physical nonlocal inverse is required.

## Probabilities and order of limits

A halo with $B$ fine links meets at most $6B$ plaquettes in four dimensions. The $SU(2)$ plaquette price lies in $[0,2]$, hence the conditional Wilson probability for the prescribed open fine-link neighborhood is at least its product-Haar mass times $e^{-12\beta B}$, independent of every exterior link. Denote this positive constant by $u$. For each of the two targets use disjoint boxes and halos. Conditional on $U$ and the single complete genuine October tag, distinct $V$-bonds are independent. Each has Haar minorant $a(z)>0$ given [in the one-block review](haar_minorization_review.md). The conditional probability for the intermediate neighborhood on any successful fine box is at least $v>0$, namely its Haar mass times the required power of $a(z)$. No lower bound on a tag likelihood or independence of different tags is required.

For $M$ disjoint candidate boxes let $J$ be the number of successful fine boxes. Conditioning first on $U$ and its tag bounds the probability of no full success by $\mathbb E(1-v)^J$. Conditional insertion tolerance for each fine box given all links outside it remains true after further conditioning only on preceding box events. Iterating the corresponding one-box bound gives
$$
\mathbb P(\text{no full success})\le(1-uv)^M .
$$
Split the candidates between the two references and apply a union bound. At fixed error, mass and couplings, $R,\delta,u,v$ stay fixed while $M\to\infty$. One can choose the error arbitrarily after taking this limit. This gives the stated convergence. The normalized noise and tag product follow from the original `StepData.noise` and `density`. [October noise and tag sum][noise]

For isotropically growing four-tori, the halos can all lie away from the antiperiodic time seam, with all fine reference links equal to the identity. At fixed admissible spatial period and growing time extent, use time slabs covering the whole periodic spatial cross section with the reference pattern repeated in those directions, and cut off only in time. At fixed admissible temporal extent and growing spatial periods, take spatial boxes wrapping the time circle and implant the PR fine temporal seam links $i\sigma_3$, with the matching intermediate seam holonomy and spatial mismatch. On the two charged adjoint colors this holonomy cancels the antiperiodic sign, so the reference pair remains covariantly periodic in the uncut direction. In both cases the fixed periods must support the stated two blocking steps and be compatible with the period-nine pattern. More generally one can wrap fixed directions and cut in growing directions. The proof supplies no joint limit with growing stiffness or varying mass unless the corresponding volume-dependent bound $M u v\to\infty$ and the varying reference errors are also established.

## Positive incoming reweightings

The same proof applies after multiplying the incoming Wilson law by the first lifted positive body $f_m(U)$ alone. When two fine fields agree outside a fixed halo, the difference of their $L_1$ matrices has rank at most a constant $r_B$ depending only on that halo, by finite range. Their norms are at most a volume-independent $C$ and their inverse norms are at most $1/\alpha$. Thus the matrix determinant ratio in either direction has absolute value at most $(1+2C/\alpha)^{r_B}$ by the rank factorization and eigenvalue bound. Positivity of the first lifted Pfaffian then controls its ratio between $(1+2C/\alpha)^{-r_B/2}$ and $(1+2C/\alpha)^{r_B/2}$. This preserves positive conditional fine insertion probability. The statement weights the first lifted scalar and still samples the outgoing intermediate links from their probability kernel. [Positive first lifted body][first]

There is also a finite-dimensional proof for the phase-quenched bare weight $|\operatorname{Pf}(C D_W(m;U))|$. For a fixed halo with fixed exterior the bare Pfaffian belongs, as a function of the halo quaternions, to a finite-dimensional polynomial space independent of the surrounding volume. Each changed link enters only the Wilson entries on its two endpoint rows and columns with fixed spin/color dimension; in a Pfaffian monomial these indices each occur at most once. The adjoint representation is quadratic in the four quaternion coordinates. Hence the total local degree is bounded solely in terms of the halo size. On this restricted finite-dimensional space, integrals of the absolute value over the whole local Haar product and over any prescribed nonempty open product neighborhood are norms: real analyticity and connectedness of $SU(2)^B$ imply that vanishing on the latter open set forces identical vanishing. By norm equivalence their ratio has a strictly positive lower bound whenever the local polynomial is nonzero. Exteriors with zero normalization have zero weight. Multiplying by the finite-energy Wilson bound again supplies fine insertion tolerance. A positive absolute-Pfaffian probability and a signed Majorana functional have different normalizations. Positivity or cancellation bounds for the complete signed two-level weight do not follow from this argument.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L159-L283
[edge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L110-L158
[noise]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L44-L74
[first]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L320-L345
