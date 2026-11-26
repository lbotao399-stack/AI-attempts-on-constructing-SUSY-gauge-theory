# Exponential decay of the sampled two-block Majorana source coefficients

On the cubic thermal tori and with the original sampled joint matrix $\mathcal L$, patches, and integrated final gauge field of the [two-scale source estimate](sampled_running_source.md), fix $K,b>0$ and set $\beta=4\log N/K$, $z_1=b\beta$. There is a fixed $\eta>0$ such that, for $|m|\le\eta$ and all sufficiently large compatible $N$, the absolute joint Pfaffian law satisfies
$$
\mathbb E_{\rm abs}\|P_T\mathcal L^{-1}P_S\|\le C e^{-cl}.
$$
Here $P_S,P_T$ project on any fine or intermediate slots in sets separated by $l$ final-cell edges. For each fixed $j\ge1$, split $2j$ orthonormal source rows into two odd groups supported on $S,T$. The integral of the supremum of their absolute raw coefficient, divided by the signed partition function, is at most $C_j e^{-cl}$. The rate $c>0$ is independent of $j$. No inverse is needed on a singular field to define the raw coefficient.

**Rare rectangles under polynomial weights.** Write $F_j$ for the comass of the charge-normalized raw $2j$-row coefficient and $\nu$ for the original Wilson and October factors. Thus $F_0$ is the absolute body. Tile with rectangles having sides in $[R,2R]$ final cells. Call a rectangle defective when at least half its nine-cells fail the original fine-plaquette or tagged outgoing noise test. The [local integral comparison](logarithmic_joint_tail.md) bounds its conditional failure probability by $q=\exp(-c_0\beta R^4)$ under every normalized nonzero $F_j\,d\nu$. The coefficient degree per link and the cap norm inequality are independent of $j$. The comparison allows arbitrary nonnegative factors measurable outside the fixed-width enlargement. For a prescribed set $D$ of rectangles select at least $|D|/J$ with disjoint enlargements. One may take $J=81$ for all sufficiently large $R$: a collar then meets only its own box or neighboring boxes in each coordinate, and greedy coloring needs at most $3^4$ colors. Successive exterior conditioning gives probability at most $q^{|D|/J}$ that every member is defective. [Exterior conditioning argument](massless_joint_exponential_decay.md)

Choose $R$ once with $c_0R^4/J>K+1$ and above all fixed thresholds. On a good rectangle the massless joint form has floor $a_0/R^2$, where $a_0=365991/1152823688$. On a defective rectangle add the identity on all its intermediate spinors. The first-cell inequality $\|x\|^2\le54W+\|Q_1x\|^2$ gives a floor $1/54$ there for the corrected massless joint form by the [variance square](running_conditional_inverse.md). Here $W$ is the internal fine Wilson kinetic energy. Choose $\eta=\tfrac12\min(a_0/R^2,1/54)$. On the sector where $D$ is the exact defect set, let $P_D$ be this intermediate-site projection and $\mathcal L_D=\mathcal L+P_D$. Adding the nonnegative interrectangle kinetic energies gives $\operatorname{Re}\mathcal L_D\ge\eta I$ on the sector for $|m|\le\eta$.

With $D$ empty the original orientation is positive by the accretive mass homotopy; also $F_j\le\eta^{-j}F_0$. The empty sector has probability at least $1-N^4 q$ under each nonzero $F_j$ and under $F_0$. Thus for large $N$,
$$
\int F_j\,d\nu\le2\eta^{-j}\int F_0\,d\nu,\qquad
\int \operatorname{Pf}(C_{01}\mathcal L)/\operatorname{Pf}(C_{01})\,d\nu
\ge(1-2N^4 q)\int F_0\,d\nu .
$$
The charge $C_{01}$ acts unitarily at each site. The orientation and the exterior source forms use the [original normalization](logarithmic_joint_sources.md).

**Removing the correction on one sector.** Let $F_0^D=|\operatorname{Pf}(C_{01}\mathcal L_D)/\operatorname{Pf}(C_{01})|$, with $D$ now a prescribed set. The added skew form $C_{01}P_D$ is a sum of $M$ disjoint on-site elementary skew pairs of unit modulus, with $M\le C R^4|D|$. This follows by putting the unitary skew charge on each corrected intermediate site into its two-dimensional orthonormal blocks. Its Grassmann exponential factors, as the square of each individual pair is zero. Expanding the added mass in the original raw integrals gives the pointwise bound
$$
 F_0^D\le\sum_{B\subseteq\{1,\ldots,M\}}F_{|B|}.
$$
The expansion holds at a vanishing original body. Using the preceding exterior bound term by term, the integral of $F_0^D$ over this exact sector, divided by $\int F_0\,d\nu$, is at most $2(1+\eta^{-1})^M q^{|D|/J}$. The probability comparison only uses the original polynomial comasses.

In the opposite direction expand the **subtracted** mass about $\mathcal L_D$ on its sector. The repaired normalized contraction is the inverse charge-skew matrix up to the original Grassmann sign. Its norm is at most $\eta^{-1}$. Conjugation by an exponential of final-cell distance alters only the eight fine Wilson hops, in norm by at most $8(e^\alpha-1)$. Fix $\alpha>0$ so this is less than $\eta/2$. Each repaired contraction between cells $i,j$ has block norm at most $2e^{-\alpha d(i,j)}/\eta$, where $d$ counts final-cell edges.

For one subset $B$ of inserted pairs, overlay their fixed on-site edges with a Wick pairing of the repaired form on the $2j$ external rows and $2|B|$ mass slots. Every inserted slot has degree two and every external slot degree one. There are $j$ alternating open paths and a matching on the remaining inserted slots. Fix the paths, including the orientation of each visited pair. All remaining Wick terms sum, with one common exterior sign, to the Pfaffian of the repaired contraction restricted to the remaining orthonormal mass slots: move the fixed contracted pairs to the front of the ordered list. This remaining Pfaffian has modulus at most $\max(1,\eta^{-1})^M$. [Exact signed path replay](check_defect_paths.py)

At least one open path crosses from $S$ to $T$ because the two groups have odd cardinalities. The on-site mass edges have length zero. Taking half the exponential of each propagator on this path supplies $e^{-\alpha l/2}$ by the triangle inequality. The remaining positive kernel on cells is bounded by $(2/\eta)e^{-\alpha d(i,j)/2}$ and has uniformly bounded row and column sums. At each visited cell there are a fixed finite number of available on-site pairs and two orientations. Ignore the prohibition against repeated vertices to upper-bound the positive sum. For a path with $p$ inserted pairs, the sum of its remaining products is at most $C^{p+1}$ for any two unit external rows, by iterating the positive kernel and applying Cauchy–Schwarz to their cellwise norms. Different path ends may have overlapping support. This argument costs no volume factor.

There are $(2j-1)!!$ endpoint matchings. The number of ordered length vectors of $j$ paths with total at most $M$ is $\binom{M+j}{j}\le2^{M+j}$. Summing also over the at most $2^M$ subsets bounds the absolute physical coefficient on this sector by
$$
(2j-1)!!\,C^{M+j} F_0^D e^{-\alpha l/2}
$$
after increasing $C$ by a fixed amount. The critical feature is the resummation of the remaining contractions into their Pfaffian before estimating absolute values. The resulting bound grows only exponentially in $M$ and is uniform over the stated external frames.

**Sum over sectors.** There are at most $(N^4)^d$ choices of $d$ rectangles. With $R$ fixed, the upper bound on the sum of the sector factors is
$$
2\sum_{\substack{d\ge0\\\mathrm{defect\ counts}}}
\exp\bigl([K\beta+C_R-c_0\beta R^4/J]d\bigr)\le4
$$
for all sufficiently large $\beta$. This proves the assertion for the signed-normalized raw coefficients. On invertible configurations the supremum of the two-row coefficient over separated unit rows equals $F_0\|P_T\mathcal L^{-1}P_S\|$ after the on-site charge identification (or one can enlarge the supports to their entire sites). For intersecting supports the earlier $F_1$ estimate suffices. The body law ignores its zeros. The construction retains the original two sampled blocks and includes every fixed negative inverse-coupling test-mass interval eventually. The interacting Ward zero and later blocks remain open. [Independent AI review](sampled_defect_expansion_review.md)
