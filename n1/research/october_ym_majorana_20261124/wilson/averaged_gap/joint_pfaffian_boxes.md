# A rare-box bound with both October kernels and the absolute joint Pfaffian

Fix the original bare mass $-1/2592\le m<0$, finite Wilson stiffness $\beta$, the two finite kernel stiffnesses $z_j=\beta_j\,\mathrm{penalty}_j$, and the two October patches. Assume the original frame and predictor branch hypotheses. On the admissible tori of [the periodic witness](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md), fix **any** final gauge field $V_2$. Integrate the fine and intermediate fields $U,V$ with probability proportional to the original Wilson density times
$$
K^{\rm g}_1(U,V) K^{\rm g}_2(V,V_2)
\left|\operatorname{Pf}(C_{01}\mathcal L(U,V))\right|.
$$
Here $K^{\rm g}_j$ are the two tag-summed October transitions, $C_{01}$ is the joint charge form and $\mathcal L$ is the local two-level matrix in (4) of the witness. Constant measure and contact normalizations cancel in this probability. At fixed parameters the least singular value of the second Schur matrix $L_2$ tends in probability to zero. Its least Hermitian eigenvalue tends in probability to $3m/(1+m)$. Both statements are uniform in $V_2$ and persist after integrating $V_2$ against the induced positive marginal. The estimates below give the dependence on the box and noise.

## Removing the affected tag factors

For fixed site tags, sum each bond tag against its predictor probabilities. The resulting one-bond noise average lies between $e^{-2z_j}/Z_j$ and $1/Z_j$, where $Z_j$ integrates $e^{-z_j\mathrm{price}}$ against probability Haar and $0\le\mathrm{price}\le2$. The remaining site tags are independent before multiplying the bond factors. A bond factor uses its own output link, the two endpoint frames, and the fine links along its connectors. Each endpoint frame and its tag probabilities depend only on its finite patch. Indeed coordinate-ordered routes between points of its box stay in the box. The minimizing predicate depends only on those links, and the original open branch has a unique normalized minimizer. Both the eligibility test and the axial branch have the same finite dependence. [Patch construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L188) · [Tag normalizations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Measurable.lean#L123-L144) · [Summed kernel](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L34-L74)

Allow arbitrary changes on a fixed finite set of fine and intermediate links. For transition $j$, delete all output bond factors whose links or connector data can change, together with every bond incident to a site whose frame or tag probabilities can change. Denote their count by $b_j$. With fixed patch radius this count is bounded independently of the torus and the exterior. In the remaining product, each affected site tag sums out to one. The positive sum left over is identical for every assignment of the variable links. Restoring the deleted factors bounds the ratio of the full kernel at any two assignments below by $e^{-2z_j b_j}$. This argument allows zero likelihood for individual tags. If $b_0$ fine plaquettes touch the variable links, the ratio for the Wilson density and both gauge kernels together is bounded below by
$$
\exp[-2\beta b_0-2z_1 b_1-2z_2 b_2].
$$

## Degree of the full joint Pfaffian in one link

Adjoin one auxiliary spin-color space per intermediate and per final site. With the original blocks $Q_1,Q_2$ and their charge-compatible adjoints, the following matrix has Schur complement $\mathcal L$ on the first two slots:
$$
\begin{pmatrix}
D_W &0&Q_1^\dagger&0\\
0&0&-\sqrt3 I&Q_2^\dagger\\
Q_1&-\sqrt3 I&-I&0\\
0&Q_2&0&-I
\end{pmatrix}.
$$
Left multiplication by the block-diagonal charge form makes it antisymmetric. Elimination of the last two slots by unit-determinant triangular congruence multiplies the joint Pfaffian by the constant Pfaffian of their negative charge forms. Hence degrees can be counted in this augmented matrix without any field-dependent inverse.

In each shortest path a link occurs at most once. Its adjoint rotation is quadratic in its four unit-quaternion components. For a given fine link each varying Wilson hopping entry uses one slot at each endpoint, so a Pfaffian matching uses at most 12 such entries. Every varying $Q_1$ entry uses an auxiliary slot at its unique first cell, giving at most 12 more. External cell edges contribute only through the hopping term. Thus the degree in any one fine quaternion is at most $48$. For an intermediate link only its own final cell's 12 auxiliary slots can occur, giving degree at most $24$. These bounds apply with every exterior link fixed.

## An explicit Haar fraction

Let $P$ be a complex polynomial of degree at most $d$ in one quaternion. Fix a target group element and translate it to the identity. Left quaternion multiplication is real linear, so the degree is preserved. Write a unit quaternion as $\cos t+\mathbf u\sin t$ for a unit imaginary direction $\mathbf u$. Its Haar angular density is $2\sin^2(t)/\pi$ on $[0,\pi]$. Fix $0<r\le\pi/2$. For fixed direction, multiplication by $e^{idt}$ turns the restriction of $P$ into an ordinary polynomial of degree $n=2d$ in $e^{it}$ with unchanged modulus.

Partition $[r/2,r]$ into $2(n+1)$ intervals of length $\Delta=r/[4(n+1)]$. Pick one node in each alternate interval where the modulus is at most $\Delta^{-1}\int_{r/2}^r |P|\,dt$. For nodes numbered $i,j$ the chord distance is at least $2\Delta |i-j|/\pi$. On the full unit circle all numerator chords in the Lagrange basis are at most two. Summing the basis bounds gives $(2\pi/\Delta)^n/n!$ by the binomial theorem. Integrating the resulting supremum bound first over $t$, then over directions, yields
$$
\int_{t\le r}|P|\,d\mathrm{Haar}
\ \ge\ \frac{2}{\pi}\sin^2(r/2)\,\Delta\, n!
       \left(\frac{\Delta}{2\pi}\right)^n
\int |P|\,d\mathrm{Haar}.
$$
Call the displayed factor $c_d(r)$. The adjoint distance from the target is $2\sin t$ for $t\le\pi/2$. Thus $r=\arcsin(\delta/2)$ suffices for an adjoint tolerance $0<\delta<2$. Fubini's theorem applies the estimate successively to each variable link with all others fixed. It permits the zero polynomial at any individual specialization.

## Spectral consequence

Take either prescribed box and its finite halo from the [two local residual constructions](wilson_rare_support_review.md). Let $B_U,B_V$ count its variable fine and intermediate links. Conditional on any exterior of positive marginal density, its success probability is at least
$$
p= e^{-2\beta b_0-2z_1 b_1-2z_2 b_2}
    c_{48}(r)^{B_U} c_{24}(r)^{B_V}>0 .
$$
The normalized probability exists. At coherent flat fields the first and second lifts are invertible throughout the mass interval, and continuity of the joint Pfaffian gives an open set of positive Haar mass. The two gauge kernels are everywhere positive after their tag sums.

At fixed tolerance use disjoint halos respecting the thermal seam. Conditional on any previous failures the same bound holds, by conditioning on the exterior of the next halo. For $M$ halos the probability of no success is at most $(1-p)^M$. Allocate disjoint halves to the two periodic reference patterns. Their deterministic joint residuals and the global first-lift bound $\|L_1^{-1}\|\le(1/54+m)^{-1}$ give the claimed limits. The bound $\|L_2\|\le4+3/(1/54+m)$ gives convergence in every finite positive absolute moment of the error. For any $q>0$ and $a>0$,
$$
\mathbb E[s_{\min}(L_2)^{-q}]
\ge a^{-q}\,\mathbb P(s_{\min}(L_2)\le a).
$$
Taking the volume limit and then $a\downarrow0$ gives divergence. At varying couplings the explicit probability estimate requires $Mp\to\infty$ for each required accuracy. The signed Ward numerator, denominator, and their ratio along the critical trajectory remain open.
