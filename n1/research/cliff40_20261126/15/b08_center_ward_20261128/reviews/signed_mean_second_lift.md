# The signed mean of the second lift with prescribed temporal data

Issue 149, Wilson–Majorana B08/C15. Independent AI calculation by OpenAI Codex for Li Botao, 30 November 2026. Input `3ab7531ff184d7f369712c4190f231d1d7dbe29b`. Take the original centered ratio-three blocks, $9\mid N$, bare mass $-4803/(10000\beta)\le m\le0$, and $\beta/\log N$ tending to a finite, strictly positive number. This includes $m=-12/(25\beta)$. The conditional expectation uses the original signed bare Pfaffian, the Wilson action, the normalized first October gauge transition and integrated terminal fermions. For the first result the October convolution order $J$ and its source branch hypotheses are fixed. All statements hold uniformly over the indicated compatible prescribed data. [Original matrices][matrices] · [October predictor][patch] · [Physical signed estimate](conditional_angular_forest.md)

## With every raw temporal link prescribed

Prescribe all raw temporal links $T$ and any subset of the spatial links on $k$ time slices, for fixed $k$. For every fixed $J,k$, the conditional mean of the Hermitian part of the second lift $L_2$ has a strictly positive lower bound independent of $N$, of the link values and of the outgoing stiffness $z\ge0$, for all sufficiently large $N$.

Let $Q_1,Q_2$ be the two shortest-path averages. Write $W$ for the massless Wilson kinetic form on a fine spinor $x$ and $B=\|Q_1x-\sqrt3 y\|$ for the first residual on the intermediate spinor $y$. The single-cell proof at fixed fine field $U$ gives
$$
 \mathbb E\big[W_C+B_C^2+\|(Q_2y)_C\|^2\mid U\big]
 \ge g(\|x_C\|^2+\|y_C\|^2),\qquad g=\frac{173}{4104000},
$$
on a fine nine-cell $C$ whenever all fundamental plaquette chords in its enclosing cube of radius $r=3(J+3)+4$ are at most the source's $\epsilon>0$. Here $W_C$ uses only internal bonds. The expectation includes all October tags and the true outgoing link noise. Every cell supplies a nonnegative massless form. [Single-cell calculation, including the value of the chord threshold][cell]

Tile the torus in units of nine-cells by rectangles with $K$ to $2K$ cells per side, where the integer $K$ will be fixed. Such a partition exists as soon as $N/9\ge K$. A box of $v$ fine sites has $v/9^4$ cells. At most a quarter have enclosing cubes crossing the boundary if $K$ is sufficiently large in terms of $r$. Each internal plaquette occurs in at most $A=(2r+1)^4$ enclosing cubes. Its Wilson price is one half its squared fundamental chord. If the total internal price is at most $\eta v$, at most $2A\eta v/\epsilon^2$ cells with interior enclosing cubes can fail the chord test. Choose $0<\eta\le\epsilon^2/(8A9^4)$. At least half the fine sites in each such box belong to cells paying $g$.

At fixed exterior, select a spanning forest of the prescribed internal links, starting with all temporal links. These form paths in an open box. The number of prescribed chords off the forest is at most $3kv/(9K)$. Choose vertex frames to agree with the prescribed forest, then use a small Haar cap about the resulting pure-gauge value at every mutable internal bond. Each disagreeing fixed chord adds at most $12$ in total plaquette price. The boundary plaquettes whose prices vary add at most $C v/K$. All other internal plaquettes have price at most eight times the squared cap radius. Choose the radius and then $K$ so that the total varying price on the product of caps is at most $\eta v/2$. The bare Pfaffian has degree at most 24 in one quaternion link. On this finite-dimensional space the cap integral of the absolute polynomial bounds its supremum up to a constant uniform in the cap center. Iteration over at most $4v$ links compares its unrestricted and cap integrals by $\exp(C_\eta v)$. The resulting conditional probability of internal price greater than $\eta v$ is at most $\exp(-\beta\eta v/2+C_\eta v)$ in the original absolute law. Exterior fibers of zero mass do not enter the marginal. The signed forest bound gives a positive normalization at every prescribed $T$ and spatial assignment. [Cap proof and frozen-source hypotheses](conditional_angular_forest.md)

Enlarge $K$, still independently of $N$, until $N^4\exp[-\beta\eta(9K)^4/4]$ tends to zero. For sufficiently large $N$ this bounds the absolute probability $\delta$ that some box exceeds its internal price. On any other box let $J_0$ be the expected massless joint form restricted to its internal bonds, its first residuals and its second cells. Write $G$ for the sites paying $g$, $f$ for the site norm of $x$ and $\bar f$ for its box average. Positivity gives $W_B,B_B^2\le J_0$ and $g\|x_G\|^2\le J_0$, where the subscript $B$ here denotes restriction to the box. Scalar Neumann Poincaré on sides at most $18K$ and the covariant norm triangle inequality give
$$
 \|f-\bar f\|^2\le (18K)^2W_B/2,\qquad
 \|x\|_B^2\le4\|x_G\|^2+5\|f-\bar f\|^2 .
$$
Since $\|y\|_B^2\le(2/3)(\|x\|_B^2+B_B^2)$, set
$$
 a_K=\left[\frac23+\frac53\left(\frac4g+\frac{5(18K)^2}{2}\right)\right]^{-1}.
$$
Then $J_0\ge a_K(\|x\|_B^2+\|y\|_B^2)$. With all boxes below the price threshold, restore the positive interbox bonds and take $|m|\le a_K$. Adding the bare mass on $x$ leaves a lower bound $a_K\|y\|^2$ on the global expected joint form. [Scalar-profile calculation][profile]

For all fields the centered-cell variance gives $\|x\|^2\le(49/2)W+\|Q_1x\|^2$. Thus $\operatorname{Re} L_1\ge(2/49+m)I$ for the first lift $L_1=D_W(m)+Q_1^\dagger Q_1$. At $m\le0$ with $1+49m/2\ge0$, the joint form exceeds or equals
$$
 m\|Q_1x\|^2+\|Q_1x-\sqrt3 y\|^2
 =(1+m)\left\|Q_1x-\frac{\sqrt3 y}{1+m}\right\|^2
   +\frac{3m}{1+m}\|y\|^2 .
$$
The Schur test $x=\sqrt3L_1^{-1}Q_1^\dagger y$ depends only on $U$. Its real joint form is the second-lift quadratic form. Also $\operatorname{Re}L_1^{-1}\ge0$ and $\|Q_2\|\le1$ give $\operatorname{Re}L_2\le4I$. The negative-sign probability $p$ in the absolute law is at most $Ce^{-c\beta^2}$ by the fixed-data forest theorem. Subtracting twice the negative-sign integral from the absolute integral gives
$$
 \operatorname{Re}\mathbb E_{\rm signed}L_2\ \ge \frac{a_K(1-\delta)+\delta\,3m/(1+m)-8p}{1-2p}I
 \ >\ \frac{a_K}{2}I
$$
eventually. The construction gives a $J$-dependent floor. The number $1/72$ and uniformity in a growing $J$ do not follow from it. [Centered-cell variance][anchor] · [Schur substitution and its scope](neumann_second_gap.md)

## Holonomies, clovers and three free temporal Haar coordinates

Let $t=N/3$ and $N\ge36$. Fix all spatial links in the fine marked slabs $[-1,1]$ and $[t-2,t+2]$ and all temporal links internal to these slabs. This pins all raw clover leaves at $0,t-1,t,t+1$. The sole embedded intermediate times in the slabs are $0$ and $N/9$. On each fine spatial line, fix the raw temporal bonds interior to the two complementary open arcs and the ordered fundamental product from slab to slab across each arc. This prescribes both ordered gap products and hence the full based Polyakov matrix. Each arc then has one free boundary-link coordinate. Prescribing only based Polyakov matrices and the measured clover links follows by integration of the stronger conditional statement. [Four-cut derivation](../physical_period/marked_temporal_arcs.md)

On a spatial line having an intermediate site, choose an anchor on each open arc. Let $X_i$ be the transporter from the base at fine time zero to anchor $i$ on its line, with positive time orientation. Reaching the second arc includes the prescribed first arc product. Each $X_i$ is therefore an independent Haar coordinate before the Wilson weight and Pfaffian are inserted. In fact, if $A,B$ are the unprescribed cut links and $F$ the fixed internal arc product, $(A,B)\mapsto(A,AFB)$ preserves product Haar. Multiplication by the known transports to the base and anchor preserves Haar again. All temporal links on lines without intermediate sites can be prescribed.

Give an anchor the residue class of the first spatial coordinate of its line on the intermediate lattice, modulo three. Within each class choose a tree on all its anchors, including those on both arcs. For each parent $i$ and child $j$, choose a fixed path on the base time slice from base $i$ to base $j$, with transporter $P_{ij}$. Prescribe the open transporter
$$
 K_{ij}=X_i^{-1}P_{ij}X_j .
$$
With one $X$ at the tree root free, $X_j=P_{ij}^{-1}X_iK_{ij}$ recovers all the members. Iterated Haar translation from the leaves proves the product disintegration into the tree-root Haar coordinate and the prescribed edge coordinates. The three trees leave exactly three free temporal Haar variables on the torus. Conditioning on these formulas is well-defined at every compatible matrix value. The forest signed estimate at full raw $T$ is uniform, so integrating the three coordinates preserves $p\le Ce^{-c\beta^2}$ for their signed vacuum. Conditioning only on nonlinear clover observables inherits the result almost everywhere in their induced marginal.

Choose an independent gauge rotation at each of the three roots. On a tree edge propagate the rotation by conjugation with the fixed $K_{ij}$, and propagate along each arc interior by the fixed temporal bonds. Set it to identity at all marked vertices and on the fully prescribed lines without intermediate sites. These gauge changes fix the arc products, the $K_{ij}$, the clovers and all the prescribed individual links. Their action on the free $X_i$ at each root is right Haar translation. They preserve each sign of the bare Pfaffian and the joint Wilson/October law. The second matrix transforms by conjugation at intermediate sites. The mean of an adjoint rotation is zero. Signwise integration over the three rotations annihilates all blocks between different classes and between a class and the marked planes. A remaining block is supported on the marked planes or on one spatial residue across the two open arcs. For literal raw $T$, this symmetry need not exist. For example, $T=I$ requires time-independent rotations. A completely fixed spatial slice with two noncommuting based loop holonomies allows only the center at their base.

For either surviving support, each center has two distinct neighbors off the support along one axis, and the nine-site strips on that axis are disjoint. Use time for the two marked planes and the first spatial direction for a residue class. Match the fine sites in a central three-cell to corresponding sites in each of these two neighboring three-cells across three straight bonds. Each bond occurs at most three times, so the sum of squared differences of the matched cell norms is at most $18W$, including at the temporal seam. Let $B_{\rm c},B_{\rm n}$ be first-residual norms on the centers and their distinct neighbors. The fine-cell variance before taking square roots gives
$$
 \sqrt3\|y\|\le B_{\rm c}+3\sqrt W
     +\sqrt{(B_{\rm n}^2+49W/2)/2}
 \le B_{\rm c}+\frac{13}{2}\sqrt{W+B_{\rm n}^2},\qquad
 W+B^2\ge\frac{12}{173}\|y\|^2 .
$$
Moreover $\|x\|^2\le(49/2)W+2B^2+6\|y\|^2$. At $m\ge-1/2592$, eventually throughout the stated running interval, the Schur test gives the following compression lower bound before taking the mean:
$$
 \left(1-\frac{49}{5184}\right)\frac{12}{173}-\frac6{2592}
 =\frac{827}{12456}.
$$
Use the upper bound $4$ on the negative-sign sector. Once $p<97/98188$, the normalized signed mean satisfies
$$
 \operatorname{Re}\mathbb E_{\rm signed}L_2
 \ \ge\ \frac{(1-p)827/12456-4p}{1-2p}I
 \ >\ I/16\ >\ I/72 .
$$
This three-coordinate result uses only covariance of the normalized October transition. It applies to its full range of stiffnesses and does not require fixed $J$ in the curvature comparison of the first section. [Original gauge covariance][orbit] · [Signed scalar arithmetic](../physical_period/marked_temporal_arcs.md)

## Exact quadrature for the matrix mean over the residual rotations

Use the twelve proper tetrahedral rotations $H$ given by cyclic coordinate permutations and diagonal signs with product one. Uniform $H$ has zero first matrix moment. Averaging a real or complex $3\times3$ color matrix over the diagonal signs deletes all off-diagonal entries, then cyclic permutations average its three diagonal entries. Conjugation therefore sends each matrix $M$ to $\operatorname{tr}(M)I/3$, the same map as adjoint Haar. For independent uniform $g,h\in H$, each pair in $(g,h,gh)$ is independent uniform because each map to two of these three coordinates is a bijection of $H^2$. Use this triple for the three roots and the fixed transporters for their conjugate frames. Each spin-resolved block of the intermediate matrix sees at most two roots. At distinct roots the two zero means annihilate the block. At a single common root the trace projection agrees with Haar even when the endpoint frames differ, since the fixed matrices can be taken outside the root integral. The marked block is fixed. Lifts of these rotations to $SU(2)$ implement the same adjoint action. The resulting 144 gauge changes reproduce the entire Haar matrix mean on each orbit of fine and outgoing configurations. The spatial integrals and sign weights remain those of the original law.

The [exact checker](check_signed_mean_second_lift.py) evaluates the twelve first moments, the nine matrix-unit conjugation averages, all three pair frequencies of the 144 triples, matched-bond multiplicities on four periods, and the rational signed thresholds. Neither signed endpoint of the Ward numerator follows from a gap for the mean of $L_2$.

[matrices]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean
[cell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/wilson_mean_gap.md
[profile]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_tail.md
[anchor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/anchor_complement.md
[orbit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/gauge_orbit_mean.md
