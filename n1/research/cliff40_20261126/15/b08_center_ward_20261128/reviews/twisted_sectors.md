# Sparse Wilson tilts and signed absolute sources in all 64 center sectors

Independent AI scientific calculation by OpenAI Codex for Li Botao, 29 November 2026. Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), B08.3. The coordinator proposed testing the exact center sector against all closed plaquette signatures. Here the original positive-transfer upper estimate and signed absolute source comparison are extended to **each** of the 64 sectors relative to the same periodic untwisted signed normalization.

### The temporal part of a plaquette twist is a unitary insertion

Let $B$ be a closed sign two-cochain on the periodic four-torus. With periodic fundamental links and the original adjoint Wilson operator, change the plaquette half-trace $w_f=\operatorname{tr}_{\mathbf2}U_f/2$ in the gauge action to $B_f w_f$. This specifies the sector in the expansion over plaquette signatures; the gluino only sees the unchanged adjoint links. Let $W_{B,S}=\prod_{f\notin S}\exp[-\beta(1-B_f w_f)]$ when the prescribed set $S$ of plaquette couplings is removed. For a vacuum or absolute coordinate minor, a change $U_e\mapsto z_e U_e$ in the Haar integration changes $B$ by the coboundary of the link signs $z_e$ and leaves the Dirac matrix exactly the same. Thus the corresponding integral depends only on the six coordinate periods of $B$, also at an inhomogeneous removal pattern.

Represent a sector by six bits $b_{ij}$, $0\le i<j\le3$. On a face parallel to axes $i,j$ put the minus sign precisely when $b_{ij}=1$ and its basepoint satisfies $x_i=x_j=N-1$. These stacks are closed and realize the six prescribed periods. In a slicing along any time direction $\tau$, the purely spatial stacks are independent of time. Every stack containing $\tau$ lies in the final temporal step. On spatial bonds define
$$
 z(x,i)=(-1)^{b_{\tau i}\mathbf1_{\{x_i=N-1\}}},\quad i\ne\tau ,
$$
with the symmetric convention for the bit $b_{\tau i}$. This is a flat spatial link-sign field. Multiplication of all spatial links by $z$ preserves product Haar measure, defines a unitary involution on the slice Hilbert space, and acts identically on the adjoint Fock coordinates. Denote it by $U_z$. It commutes with the vertex gauge transformations and therefore acts unitarily on the physical subspace.

Use antiperiodic spin in all axes in the auxiliary partition $Z_{\rm A}(B,S)$. At step $j$ let $A_j$ be the positive one-Majorana onsite operator multiplied by the entire spatial gauge weight for that slice. A factor $\exp[-\beta(1+w_f)]$ from a negative spatial stack is still positive multiplication. At every unremoved temporal bond take the ordinary positive Wilson convolution and at each removed temporal bond the constant-one convolution, giving the positive product operator $K_j$. On the seam the exact kernel is $K_j(X,zY)$, since the product of the two temporal free-spin and gauge-holonomy operations supplies the original antiperiodic closure and the designated plaquettes have the extra central sign. As an operator this seam kernel is $K_j U_z$; $z=z^{-1}$. The flat sign transformation commutes with each $K_j$ by centrality, and with each $A_j$ since all spatial plaquettes and adjoint spatial hops are invariant. The periodic temporal gauge fixing still leaves its physical Gauss projector. Hence the exact auxiliary trace is
$$
 Z_{\rm A}(B,S)=\operatorname{Tr}_{\rm phys}
 \left(U_z\prod_{j=0}^{N-1} A_jK_j\right)
$$
up to the same field-independent fermion normalization for all sectors and tilts. The original thermal source construction gives the ordinary trace along every all-antiperiodic axis. [Spatial Majorana operator and gauge kernel](../../b08_signal/determinant/sources/all_slab_majorana_transfer.md) · [Temporal holonomy and ordinary spin trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

Apply the mixed-orientation Schatten bound to the $2N$ cyclic factors $A_j^{1/2}K_j^{1/2}$ and $K_j^{1/2}A_{j+1}^{1/2}$, inserting $U_z$ at Schatten exponent infinity with operator norm one. The resulting geometric-mean trace factors repeat the temporal tilt pattern of $j$ and the spatial tilt pattern of $j$ or $j+1$. They retain all the purely spatial twist stacks, which are time-independent, and have **no twist containing the disseminated axis**. Re-quantizing in the next axis uses its corresponding seam unitary and repeats the argument. The original twist stacks never migrate into new coordinate planes. After four axes every terminal trace is untwisted, with each plaquette orientation entirely present or entirely removed. Independent uniform selections of $j$ and its adjacent slice preserve the expected count of marked plaquettes exactly at each replication; a nonempty terminal pattern has at least $V=N^4$ marks. The fraction of nonempty terminal traces is consequently at most $|S|/V$. Using the untwisted full-norm upper and canonical lower pressure bounds in the [signed sparse comparison](tilted_absolute_sources.md), in exactly its normalization $C(m,g_N)$,
$$
 \frac{|Z_{\rm A}(B,S)|}{Z_{\rm A}(0,\varnothing)}
 \le C(m,g_N)^{|S|}.                                                \tag{1}
$$
In the notation on the right and below, $0$ is the trivial two-cohomology class. In particular every auxiliary twisted partition at $S=\varnothing$ is bounded in modulus by the untwisted one, without degradation by a constant to the volume power. Neither odd periods nor simultaneous twists in several planes require a reflection-tiling argument. [Mixed Schatten factors and count preservation](positive_sea_contours.md)

### Absolute signed source bounds in the original spin structure

Let $P_{m,I}$ denote the original complementary Pfaffian with $2l$ inserted coordinates, and $Z_m$ the **untwisted** physical signed vacuum partition with its original spin structure. At every link the conditional Wilson log density for $W_{B,S}$ is still a linear functional of the unit quaternion with coefficient of norm at most $6\beta$: negating a fixed plaquette weight negates precisely its single staple term in that functional. The nonnegative density and the degree-four coordinate minor therefore have exactly the conditional angular estimate used in the microbox proof. The common good-field complement has probability at most $\eta$ under each twisted, tilted absolute vacuum or nonzero absolute coordinate-minor law. On the good set the full inverse norm bound $1/b$, positivity of the oriented vacuum and spin-change log bound $E_N$ are properties of the original adjoint matrix, unchanged by $B$. Applying the argument of equation (2) in the [signed normalization review](tilted_absolute_sources.md) first to the actual twisted numerator, then to the untwisted denominator, gives
$$
 \frac1{Z_m}\int W_{B,S}|P_{m,I}|\,dH
 \le b^{-l}\frac{e^{2E_N}}{(1-2\eta)^2}C(m,g_N)^{|S|}.              \tag{2}
$$
Indeed the twisted integral is at most $b^{-l}e^{E_N}Z_{\rm A}(B,S)/(1-2\eta)$; this auxiliary signed partition is positive by the good-set comparison in this mass range. The untwisted auxiliary partition is at most $e^{E_N}Z_m/(1-2\eta)$. Thus (1) suffices without a lower bound on any nontrivial twisted partition. The estimates hold throughout the previously stated signed mass window and eventually at all compatible cutoff periods.

### Which flux sector the adjoint field identifies

At a fixed adjoint configuration assign all closed sign cochains their Wilson weights, with the same counting multiplicity per signature in each of the 64 sectors. Let $p_B$ be the normalized conditional probability of the sector $B$ relative to periodic fundamental lifts. A change of periodic fundamental representative translates the sign cochains by a coboundary and leaves every $p_B$ invariant. Take an actual sample in sector $B$ by drawing periodic links with weight $W_{B,\varnothing}$, using $B_fU_f$ for its plaquette matrix. At its adjoint field draw an independent expanded signature. A non-$B$ result has a nonexact relative closed cochain. A common-cube component is closed separately; if all components had size less than $N^2$, each would be exact by its parallel coordinate periods. Thus at least one connected component has size $n\ge N^2$.

Fix the first field and a prescribed component $D$ with $n$ faces. Flipping this entire closed component in the expanded signature alone gives another admissible signature, even if its sector changes. The injective weight comparison bounds this component's probability by $\min\{1,\exp[-2\beta(n-E_B(D))]\}\le\exp[-\beta n+\beta E_B(D)]$, with $E_B(D)=\sum_{f\in D}(1-B_fw_f)$. Integrating tilts exactly the faces in $D$ on the actual sector-$B$ sample. Use (2), count at most $6V\,80^{n-1}$ connected possibilities, and sum. With $a_N=C(m,g_N)e^{-\beta}$ this proves
$$
 \frac1{Z_m}\int W_{B,\varnothing}|P_{m,I}|(1-p_B)\,dH
 \le
 6V b^{-l}\frac{e^{2E_N}}{(1-2\eta)^2}
 \frac{(80a_N)^{N^2}}{80(1-80a_N)} .                               \tag{3}
$$
For fixed $l$ its logarithmic upper rate divided by $N^2\log N$ is $-4/K_0$ on the physical family. Each sector is consequently concentrated, in these original absolute-source units, in its own disjoint region where its posterior exceeds one half, up to twice (3). The same bound controls any number of bounded probes tested in total variation on that sector. A mark defined only on periodic fundamental links requires a bounded extension before integrating it over nontrivial sectors; their plaquette cochains need not be exact. Equation (3) does not divide by an unknown twisted-sector partition.
