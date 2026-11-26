# Independent AI scope review of the residual-gauge mean at a fixed final field

Human operator Li Botao. Reviewer OpenAI Codex, independently assigned from the theorem's drafting agent. Wilson–Majorana route, B08. Repository input `4554ba9c48940114ffe0a37a03b298b3ee4cf39b` (PR167), frozen October source `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Reviewed 26 November 2026. [B08 research scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15) · [PR167 source work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/148)

**Verdict.** On centered ratio-three tori supporting two steps, under any positive residual-gauge-invariant probability at a fixed final connection, the mean Hermitian part of the second Schur matrix is at least $139/864$ times the identity for $|m|\le1/2592$. The stated $1/8$ follows. For the normalized signed mean the proposed negative-mass-fraction threshold $8/295$ suffices for a $1/72$ gap. Here the fraction measures negative scalar weight, separately from the bare mass $m$.

**Invariance and the surviving matrix blocks.** Write $U,V,V_2$ for the fine, intermediate and fixed final gauge fields. In `Calendar.BlockControl.gauge` the coarse transformation equals the restriction of the fine one to its embedded coarse sites. Take arbitrary independent group elements on the intermediate sites outside the embedded final set, take the identity on the final set, and extend to the fine torus with the required values at the embedded intermediate sites. The two exact October kernels are jointly unchanged. The Wilson link measure and every gauge-invariant scalar weighting are unchanged. In particular the canonical positive weight formed from the actual two transition densities, Wilson density and positive first lifted scalar has this invariance at each fixed $V_2$. If a conditional law is defined only as an abstract regular disintegration, its values on exceptional final fields require a specified version. The explicit kernels define the canonical version at every final field with positive normalizer. [Frozen gauge identity][gauge] · [Normalized kernels and first lifted scalar][weight]

Each path transport transforms only at its endpoints; the intermediate matrix therefore changes by conjugation in the site adjoint representation on the full spin-color fiber. Averaging a nontrivial adjoint rotation at one free site kills any block between that site and a different site, since $\int\operatorname{Ad}(g)\,dg=0$. All embedded final sites can retain mutual cross terms. Each remaining intermediate site is a separate diagonal block. Its color action is scalar because the adjoint representation of $SU(2)$ is irreducible over the complex numbers. The following coercivity estimate on vectors supported on any one intermediate residue class modulo three therefore applies to each surviving block. This argument permits an arbitrary spin matrix inside an individual diagonal color-scalar block.

**Sparse vectors and star constants.** Let $Q=Q_1(U)$. For fine spinor $x$ define $W=\tfrac12\sum_{e\,\mathrm{positive\ fine\ bonds}}\|\nabla_e x\|^2$, with the actual thermal covariant differences. Put $B=\|Qx-\sqrt3 y\|$, where $y$ is supported on one intermediate residue class. In each fine three-cell $C$, the loss $\|x_C\|^2-\|(Qx)_C\|^2$ is 81 times the uniform site-and-shortest-path variance of the transported spins. Testing the variance against the value at the root and applying Cauchy–Schwarz along a path of length $k$ gives an edge coefficient at most $27$: following $j$ prescribed steps, the probability to traverse the fixed edge on a path to an extending endpoint is $j!(k-j-1)!/k!$, and there are at most $3^{3-j}$ extending endpoints. Hence
$$
\|x_C\|^2-\|(Qx)_C\|^2\le54 W_C ,
$$
where $W_C$ retains the internal positive bonds of $C$. This holds simultaneously on disjoint cells.

Denote the active fine three-cells by $A$ and their eight neighboring three-cells by $S$. The radius-four stars fit into disjoint nine-cells centered at the active fine centers, including for translated residue classes on the torus. Write $X_A,X_S$ for the respective restrictions' spinor norms. Copying each active fine coordinate to the same offset in all eight neighboring fine cells produces eight translated values. On a fixed oriented coordinate line, the three initial coordinates $-1,0,1$ each move both right and left by three. The multiplicities on the successive edges of the nine-site line are $1,2,3,3,3,3,2,1$. Cauchy–Schwarz along the three-step paths followed by summation therefore costs $3\cdot3\cdot 2W=18W$. The distance of spinor norms is at most the covariantly transported spinor difference; the original seam stays unitary. The triangle inequality gives $\sqrt8 X_A\le X_S+\sqrt{18W}$.

The target vector vanishes on $S$, and $Q$ is a contraction on $A$. Thus $\sqrt3\|y\|\le B_A+X_A$ and $X_S\le B_S+\sqrt{54W}$, with $B_A,B_S$ the restricted residual norms. The two residual components have disjoint supports. This gives
$$
\sqrt3\|y\|\le\sqrt{9/8}\,B+
(3/2+\sqrt{54/8})\sqrt W,\qquad
9/8+(3/2+\sqrt{54/8})^2=81/8+9\sqrt3/2<18 .
$$
Hence $W+B^2\ge\|y\|^2/6$. Summing the cell variance globally yields
$$
\|x\|^2\le54W+\|Qx\|^2\le54W+2B^2+6\|y\|^2 .
$$
For $m\ge-1/2592$ these estimates imply
$$
m\|x\|^2+W+B^2\ge
\frac{47}{48}(W+B^2)-\frac{\|y\|^2}{432}
\ge\frac{139}{864}\|y\|^2 .
$$
These bounds use every original spinor component and require no smoothness or coupling hypothesis on the links. The pointwise Schur estimate here is a restricted quadratic form on $y$. To obtain it instantiate $x=\sqrt3 L_1^{-1}Q^\dagger y$ in the true joint form; the first joint row is then zero, and the second gives exactly the Schur form on $y$. Its extra contribution $\|Q_2y\|^2$ is nonnegative. Literal minimization of the real joint form generally produces the Schur complement of its Hermitian part, which may differ from the Hermitian part of the nonnormal Schur matrix. The chosen substitution proves the required implication. [Exact physical joint and Schur matrices][mat]

**Signed threshold.** Pointwise $\operatorname{Re}L_1^{-1}=L_1^{-\dagger}(\operatorname{Re}L_1)L_1^{-1}\ge0$. The exact Schur formula and $\|Q_2\|\le1$ imply $\operatorname{Re}L_2\le4I$. Let $p$ be the negative Jordan mass divided by the total variation of a real invariant scalar weight; require $p<1/2$ and positive total variation. Both Jordan parts inherit invariance by uniqueness, and each nonempty normalized part obeys the positive-law theorem. With lower bound $c$ the normalized signed mean is consequently at least
$$
\frac{(1-p)c-4p}{1-2p}I .
$$
For $c=1/8$ this coefficient is at least $1/72$ precisely when $p\le8/295$, and is positive for $p<1/33$. Using $c=139/864$, the sufficient $1/72$ threshold improves to $p\le127/3571$. No estimate on the physical negative Jordan mass is assumed to hold. The conclusion controls an averaged matrix. The source-bearing Berezin integral, its reciprocal, and the existence of the tuned interacting Ward trajectory remain separate. This is an analytic AI scope review; no cluster, numerical simulation, Lean proof or external publication was used.

[gauge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L120-L134
[weight]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L320-L352
[mat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L47-L95
