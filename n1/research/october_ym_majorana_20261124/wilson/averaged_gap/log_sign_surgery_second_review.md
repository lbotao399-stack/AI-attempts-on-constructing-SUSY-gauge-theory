# Second review of the logarithmic-coupling, two-step Wilson sign estimate

For the original joint two-step Pfaffian, the unconditional estimate holds on admissible growing $N^4$ tori with both fixed October patches, their predictor hypotheses, the final gauge links integrated, $\beta=4\log N/K$ for fixed $K>0$, first noise stiffness $z_1=b\beta$ for fixed $b>0$, and $m_N\to0$. For every $A>0$ its negative-sign probability under the normalized joint absolute law is $O_A(N^{-A})$. The mass-dependent onset can be arbitrarily late. The following checks address the dependence of the conditional denominator on the exterior, the deterministic bridge and the signed normalization.

**A conditional comparison.** Tile each axis of the final-cell torus by intervals with between $R$ and $2R$ sites for fixed integer $R$. This is possible once each side exceeds $2R$. For one block enlarge its fine box by the fixed width of the enclosing plaquette and connector patches. Vary every fine link internal to this enlarged box. Include in the variable intermediate links all internal output bonds of the target cells and every output factor whose connector, frame, bond-tag probabilities or incident site-tag probabilities could change when those fine links vary. The number of variable links of either kind is bounded by a constant times $R^4$. There are at most $CR^3$ plaquettes with at least one variable fine link and at least one exterior fine link. All constants here are uniform in the exterior and $R$ above the fixed patch scale.

Condition on the remaining fine and intermediate links. The complete joint Pfaffian $P$ is a polynomial in the variable links, independent of the genuine site and bond tags. The per-bond Haar normalizers of the first noise are constant and cancel. After summation the second transition is identically one upon integration of all final links. If the block has no good cell, each of at least $R^4$ failures supplies either a tested fine plaquette of price above $\epsilon^2/8$ or a tested intermediate link of price above $\eta^2/2$ relative to its actual tagged predictor. A fine plaquette appears in at most $(D+1)^4$ enclosing patches, where $D$ bounds the patch side, and the tested intermediate bond sets are disjoint. Thus, for the sum of fine and $b$-weighted noise prices in the selected factors, the event costs at least

$$
aR^4,\qquad a=\min\left\{\frac{\epsilon^2}{8(D+1)^4},\frac{b\eta^2}{2}\right\}>0 .
$$

In the numerator discard these factors after extracting $\exp(-\beta aR^4)$. All output factors remaining at fixed unaltered site tags depend only on exterior links and unaltered site tags. Sum the deleted bond-tag probabilities and the affected site-tag probabilities in that order. Each sum is one. The resulting exterior multiplier times the Haar integral of $|P|$ over all variable links is the common reference for the two bounds.

In the denominator first restrict every variable fine link to angular radius $r$ about the identity. Restrict every variable intermediate link to angular radius $r$ about its own genuine prediction, conditional on all fine links and complete tags. An internal plaquette has chord at most $4r$ and price at most $8r^2$. A capped output bond has price at most $r^2/2$. Each crossing plaquette costs at most $2$. Choose fixed $r>0$ small enough that the total interior cost is at most $aR^4/2$ uniformly in these boxes. The boundary price is at most $CR^3$.

The one-quaternion Haar bound gives a fraction $c_{24}(r)>0$ per capped intermediate link for the integral of $|P|$. Apply it to all intermediate links **before summing tags**. Their targets depend on the fine links and the tags, independently of all intermediate variables. After cap removal the integrated polynomial weight is tag-independent. Summing the same affected tags as in the numerator leaves the same exterior factor. The fine caps can now be removed with fraction $c_{48}(r)>0$ per variable fine link. This last step applies for every specialization of the other fine links and all intermediate links and then integrates; the link-integrated absolute value need not itself be a polynomial. The bound also covers pointwise polynomial specializations that vanish identically. At every exterior of positive absolute marginal mass the common comparison integral is positive. Consequently, for a constant $C_R$ depending on the fixed $R$ and caps,

$$
\mathbb P_{|P|}(\text{no good cell in the block}\mid\text{exterior})
\le C_R\exp[-\beta(aR^4/2-CR^3)] .
$$

No affected tag probability was bounded from below. Conditioning beforehand on such a tag would invalidate the fine-link interpolation. Choosing only bulk intermediate bonds to vary instead requires deleting every additionally affected exterior bond factor; the worst-case price of their fixed-width collar adds at most another $CR^3$. The local cap replacement is permitted by product Haar on unrestricted fundamental links. A fixed exterior holonomy can affect the crossing plaquettes; their full worst-case cost is already present. A fixed topological-charge constraint would define a different law. [Conditional polynomial comparison](joint_pfaffian_boxes.md) · [Definition of a good cell and the actual outgoing noise](absolute_joint_mean.md)

**An anchor in each block.** The previous nine-cell star criterion alone gives no implication from a negative sign to a large empty block. At $m=0$ let $x,y$ be the fine and intermediate spinors of one block. Keep only internal fine bonds in the Wilson kinetic energy $W$. The two complete centered blocks $Q_1,Q_2$ use cells entirely contained in the block. Its retained Hermitian energy is

$$
E=W+\|Q_1 x-\sqrt3\,y\|^2+\|Q_2y\|^2.
$$

If there is one good cell, its local bound gives $\|x_*\|^2\le E/c_g$ at any chosen fine site in it, with $c_g=121997/4104000>0$. There are at most $V_R=(18R)^4$ fine sites in the block and any site can be reached from that anchor by at most $d_R=72R$ internal steps. Unitarity of each parallel transport, including the thermal seam sign, and Cauchy–Schwarz give

$$
\|x\|^2\le V_R(2/c_g+4d_R)E,\qquad
\|y\|^2\le\tfrac23(\|x\|^2+E).
$$

The second inequality uses $\|Q_1\|\le1$. Hence the block retains a coercivity constant

$$
\alpha_R=\left[\tfrac53 V_R(2/c_g+4d_R)+\tfrac23\right]^{-1}>0.
$$

Summing disjoint blocks and restoring the omitted nonnegative fine edges proves $\operatorname{Re}\mathcal L(m_N)\ge(\alpha_R-|m_N|)I$ whenever every tile has one good cell. This calculation needs neither a simultaneous flat gauge nor trivial parallel transport around a cycle. For a fixed $R$ the coefficient eventually exceeds $\alpha_R/2$. The interpolation $(1-t)I+t\mathcal L(m_N)$ preserves accretivity, the real Majorana structure and charge antisymmetry. The normalized joint Pfaffian follows the positive orientation at $I$. Every negative configuration must therefore have a tile with all cells bad.

**Limit and mean.** There are at most $N^4$ tiles. For any $A>0$ first choose $R$ so $(4/K)(aR^4/2-CR^3)>4+A$, then choose $N$ so the tiling exists and $|m_N|<\alpha_R/2$. The preceding bound gives $p_-=\mathbb P_{|P|}(P<0)=O_A(N^{-A})$. This bound holds for the unrestricted tag-summed measure. The sign sectors are invariant under the gauge rotations of the two-step mean proof. Their lower and upper Hermitian means give

$$
\mathbb E_{\mathrm{signed}}\,\operatorname{Re}L_2
\ge \frac{(1-p_-)\,139/864-4p_-}{1-2p_-} I
>\frac1{72}I
\qquad(p_-<127/3571).
$$

The signed vacuum normalization divided by the absolute one is $1-2p_-$. For positive members of a sequence $m_N\to0$ the mass strengthens the zero-mass joint form. The class estimate used in the gauge-orbit lower bound requires only $m_N\ge-1/2592$ eventually. The result concerns the unconditional two-step joint body and a normalized mean of its original second lift. Holding the final links fixed retains their second kernel, and the absolute bare Wilson Pfaffian defines another law. The two marked Ward insertions may have unbounded Pfaffian-normalized representatives near a kernel. This vacuum sign estimate supplies neither a lower bound on their Ward determinant nor a Ward mass bracket or a critical trajectory. [Sign-sector orbit bound](gauge_orbit_mean.md) · [Separate B08 Ward criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5fb/n1/research/team_20261124/b08/README.md)
