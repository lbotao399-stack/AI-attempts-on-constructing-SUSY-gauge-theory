# Exact Wilson gauge equation at every blocking depth along the final forest axis

The original [root paths](../../../stage40_20261124/extraction/forest_symmetry_and_channels.md) traverse axes in order $0,1,2,3$. At any depth $j$ independently left-rotate any of the retained axis-$3$ links. There is an exact measure-preserving lift on the full compact gauge history which fixes all the [normalized gauge and ordered Majorana kernels](critical_mass_physical_eom_contact_lift.md). A rotation of one terminal edge rotates precisely $27^j$ original links. No curvature, coupling, mass, or spectral hypothesis enters this identity.

**Private crossings.** In a single side-three block fix an axis-$3$ edge. For each of the 27 transverse offsets let $T_r$ be the path from the fine source root along the transverse root connector, then three steps on the axis-$3$ line, and back along the reversed transverse connector to the target root. An offset whose last coordinate is $s\in\{0,1,2\}$ gives exactly $T_r$. Indeed the two additional axis segments in the source and target connectors, of length $s$, cancel the displacement of the starting point of the three-step segment as oriented words. The [actual quaternion mean](../../../stage40_20261124/compact/averaged_compact_coercivity.md) is consequently $M=27^{-1}\sum_{r\;\mathrm{transverse\ offsets}}T_r$. Factor $T_r=L_r B_r H_r$ at its unique boundary-crossing bond $B_r$ with positive orientation. The prefix $L_r$ and suffix $H_r$ contain only intra-cell bonds. Each $B_r$ appears in no other coarse edge's paths and in no root forest. This holds simultaneously for all coarse edges in this direction, including neighboring cells on the periodic torus.

Given $g\in SU(2)$, apply to the output $V$ and to its 27 private crossings the changes
$$
 V\longmapsto gV,\qquad B_r\longmapsto L_r^{-1}gL_r B_r .
 \tag{1}
$$
Every $T_r$ becomes $gT_r$, so $M\mapsto gM$. Haar invariance gives $k(gV;gM)=k(V;M)$ also at $M=0$. Every other transition and every spinor average $Q$ is unchanged. The angular rotations in (1) depend only on the unchanged intra-cell bonds. Thus the simultaneous change is Haar preserving and composes by the ordinary multiplication of the $g$'s.

Apply (1) recursively down to the original links: the conjugate rotation assigned to each incoming edge is its prescribed rotation for the preceding block. All such edges are axis-$3$ boundary crossings. Across the levels every conjugating prefix consists solely of unchanged links of that level. Conditioning on these prefixes leaves a product of fixed Haar translations on the respective crossings. Distinct terminal edges have disjoint descendant sets and one marked terminal edge has $27^i$ descendants $i$ levels earlier. All original gauge history kernels and all $Q_i$ are fixed. The temporal thermal seam enters the unchanged gluino averages with its original sign.

**Undivided force insertions.** Let $w$ be the original microscopic Wilson gauge and Berezin density, $dH$ the reference measures on all layers, $K$ their original product of kernels, and $Z=\int wK\,dH$. For one terminal generator $X$ and all its lifted generators let $Y_i$ denote the corresponding sum of left link derivatives at level $i$, from fine level zero to retained level $j$. The compact change of variables gives, for every smooth ordered gauge–Majorana test $\Phi$,
$$
 \frac1Z\int (Y_0w)\Phi K\,dH
   =-\left\langle\sum_{i=0}^jY_i\Phi\right\rangle .
 \tag{2}
$$
Here $Y_j=X_V$. Each fine summand in $Y_0w$ differentiates the original Wilson gauge action and the two-gluino hopping term at its private link, in its transported Lie-algebra direction. The Haar divergences vanish separately on all layers, since every coefficient is independent of its differentiated bond. Formula (2) includes the coincident contacts of gauge-dependent source rows on any layer and still applies before performing any fermion integration at a zero of the original Pfaffian.

For a test depending only on retained variables, the right side is $-\langle X_V\Phi\rangle$. This identifies the entire sum of $27^j$ microscopic equations against a terminal gauge test without a multiplicative $27^j$ loss. More generally take a tuple of finite terminal rotations $g$, and let $g\cdot U$ denote the lifted history and $U_0$ its microscopic field. Simultaneous Haar invariance gives
$$
 \frac1Z\int w((g\cdot U)_0)\,\Phi(U)K(U)\,dH
      =\langle\Phi(g^{-1}\cdot U)\rangle .
 \tag{3}
$$
Successive directional derivatives give every ordered differentiated-density insertion, with all derivatives of the local hopping and gauge action retained. The order on the right is determined by differentiating the same finite group word. The fixed prefixes and (1) also identify the individual microscopic transports in each insertion.

On the [strict-pole compatible refinements](critical_mass_canonical_pinned_radius.md) take a terminal gauge test and an additional word in original fine coordinates independent of all differentiated links. Weight the undifferentiated fine generators by any $h>\sqrt{2G_4(0)}$. The absolute value of the unconditioned left side of (2) is at most $(1+C_sN^{-s})$ times the supremum of the canonical coefficient sum of $X_V\Phi$, for each fixed $s>0$, uniformly in $j$. The same estimate applied to the differentiated terminal test in (3) gives the higher contact bounds. Fixed terminal fermion words after their exact Gaussian contact integration obey the mixed physical source bounds of the same theorem. The exact finite-depth equation is along axis $3$ of this specified forest. Identifying a continuum local gauge force and an interacting continuum hierarchy requires additional estimates.
