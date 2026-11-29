# Separated center signs in the unrestricted positive-mass sea

Independent AI scientific review by OpenAI Codex for Li Botao, 29 November 2026. Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Take $N=3t\ge36$, $V=N^4$, $\beta=4\log N$, and the original strictly positive sea mass $m=1/2592$. The same calculation applies at each fixed $m>0$ with constants depending on $m$. The coordinating author proposed switching the spatial spin seams before estimating sparse plaquette events and pointed out the all-period positive-tilt proof for a single marked face.

For a fixed adjoint field choose any fundamental lift measurably. Let $\xi_f$ be the relative sign on a plaquette $f$ when its fundamental links are drawn with their **actual conditional Wilson probabilities**. Changing the chosen representative multiplies each $\xi_f$ by a deterministic sign, leaving the absolute covariance unchanged. For faces $f,g$ put $k=\min\{d_{\rm cube}(f,g)+1,N^2\}$, where adjacent faces belong to one three-cube. In the unrestricted physical positive-mass law,
$$
 \mathbb E_m\!\left[
 \big|\operatorname{Cov}(\xi_f,\xi_g\mid\operatorname{Ad}U)\big|
 \right]\le 2e^{2d_N}\,80^{k-1}(C_m\beta^6e^{-\beta})^k                    \tag{1}
$$
for all sufficiently large $N$, with a finite $N$-independent $C_m$. Here
$$
 d_N=\frac{12N^3(m+4)}m\left(\frac4{m+4}\right)^N\longrightarrow0 .
$$
Every original source leaf and sink leaf at separations $t,t\pm1$ has $k\ge t-1$. The logarithm of the left side of (1), divided by $(t-1)\log N$, has upper limit at most $-4$. A separate mass cap extending to negative masses requires estimates for the sign of the vacuum.

### Positive sparse tilts at even and odd periods

The [original single-face transfer calculation, sections 1–4](../../b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md) changes the spatial spin signs to antiperiodic in an intermediate measure. Along any chosen time direction the ordinary coherent trace supplies its antiperiodic spin seam. A transverse spin seam multiplies the corresponding covariant shift matrix by real link signs. The shift remains real unitary, so the spatial Wilson block is at least $(1-6\kappa)I$ at $\kappa=1/(2m+8)$, the pairing block is antisymmetric, and the one-Majorana slice operator $F$ is positive. The seam signs commute with every vertex gauge transformation. Integrating the remaining temporal holonomies inserts the orthogonal projector onto the gauge-invariant Hilbert space in each trace. These assertions use the [spatial congruence, equations (4)–(14)](../../b08_signal/determinant/sources/all_slab_majorana_transfer.md) and the [thermal trace, equations (19)–(23)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md).

On an even side the same kernel gives site reflection positivity for gauge-invariant gauge cylinder functions on a half slab: gauge-fix the internal temporal links and insert the bounded function in that half-slab kernel. Split the endpoint slice factors $vF$ as $M M$, $M=(vF)^{1/2}$, where $v$ is the original product of spatial Wilson plaquette weights. The reflected half reverses all kernels, conjugates the scalar insertion and takes the Fock adjoint. Gluing at both common site planes gives $\operatorname{Tr}_{\rm phys}(A^\dagger A)\ge0$ for the gauge-equivariant half-kernel $A$ with endpoint factors $M$. Temporal gauge fixing on this pair of halves leaves the holonomy projector in the trace. For all $N$ the following tilt calculation uses positive single-step operators directly.

Fix one plaquette orientation and any set $S$ of its faces. Write $Z(S)$ for the all-antiperiodic partition function with their couplings set to zero, so its integrand is the original one multiplied by $\exp[\beta\sum_{f\in S}(1-\tfrac12\operatorname{tr}U_f)]$. Choose the first axis as time and write $S_j$ for the pattern at time layer $j$. When the time axis belongs to the marked orientation, the inter-slice product kernel $K_j$ has a constant-one convolution at the marked bonds and the original Wilson convolution at the other bonds. All factors are positive semidefinite, by the nonnegative character coefficients. Thus $H_j=M K_j M$ is positive on the physical space. When the time axis is transverse, all marked faces are spatial. Write $f_j$ for the exponential tilt in that time slice and $K$ for the original inter-slice convolution. Take $H_j=K^{1/2}(v F f_j)K^{1/2}$, which is positive since $f_j$ is a positive scalar multiplication. The two forms give exactly $Z(S)=\operatorname{Tr}_{\rm phys}\prod_{j=0}^{N-1}H_j$, with the same field-independent normalization in all partitions. The products are trace class and $\operatorname{Tr}_{\rm phys}H_j^N$ is exactly the partition with the pattern $S_j$ repeated on every slice of this axis. Schatten Hölder yields
$$
 Z(S)\le\prod_{j=0}^{N-1}(\operatorname{Tr}_{\rm phys}H_j^N)^{1/N}.
$$
Apply this step in succession to the four axes of each resulting partition. After all four steps each original basepoint gives a fully occupied or fully empty orientation, according to whether its own plaquette was marked. Consequently, if $\mathcal O$ denotes all $V$ faces of this orientation,
$$
 \frac{Z(S)}{Z(\varnothing)}
 \le\left[\frac{Z(\mathcal O)}{Z(\varnothing)}\right]^{|S|/V}.             \tag{2}
$$
The argument allows overlapping marks and arbitrary patterns in each slice. The zero-coupling constant-one temporal convolution is a positive projection; a bad-face indicator itself need not define a positive convolution.

The coordinating author supplied a stronger split-step argument for mixed orientations. At time slice $j$ let $A_j=v_jF$ be the onsite operator including its entire spatial tilt, and let $K_j$ be the positive convolution including every tilted temporal bond in the step $j\to j+1$. Temporal gauge fixing and holonomy averaging give $\operatorname{Tr}_{\rm phys}\prod_j A_jK_j$. Each $A_j$ is positive bounded and each $K_j$ is positive trace class. Factor the word cyclically into its $2N$ factors
$$
 A_j^{1/2}K_j^{1/2},\qquad K_j^{1/2}A_{j+1}^{1/2}.
$$
Both belong to the Schatten class of order $2N$. In the first factor its norm to power $2N$ is $\operatorname{Tr}_{\rm phys}(K_j^{1/2}A_jK_j^{1/2})^N$. In the second it is $\operatorname{Tr}_{\rm phys}(K_j^{1/2}A_{j+1}K_j^{1/2})^N$, using the equality of the nonzero squared singular spectra of a compact operator and its adjoint. Thus Schatten Hölder bounds the original partition by the geometric mean of $2N$ partitions, each repeating a complete temporal step pattern from $j$ and a complete spatial slice pattern from $j$ or $j+1$. This operation preserves translation invariance in all previously disseminated axes.

Under the uniform selection of one of the $2N$ new patterns, the expected number of marked plaquettes is exactly $|S|$: each original temporal pattern occurs twice with factor $N/(2N)$, and each spatial pattern occurs twice with the same factor. Iterate through all four axes. Every terminal pattern consists of full orientations. Its expected number of marked plaquettes is still $|S|$, while every nonempty pattern has at least $V$ marks. Consequently its nonempty probability is at most $|S|/V$. If every terminal partition ratio is at most $L^V$ with $L\ge1$, this proves
$$
 Z(S)/Z(\varnothing)\le L^{|S|}                                    \tag{2a}
$$
for **every** prescribed face set, also at odd periods.

### Pressure cost and restoration of the three original seams

On every field the complete normalized oriented Pfaffian lies between $m^{6V}$ and $(8+m)^{6V}$: the Hermitian part of $D_m$ is at least $mI$, the full operator norm is at most $8+m$, and the Pfaffian orientation is fixed by positive mass. For the lower denominator bound gauge-fix a spanning tree to identity. Put each of the remaining $3V+1$ links in a quaternion chord ball of radius $\beta^{-1/2}$ about identity. Its probability is at least $\beta^{-3/2}/16$. Every plaquette chord is at most $4\beta^{-1/2}$, so its Wilson energy $1-\operatorname{tr}U_f/2$ is at most $8/\beta$. This gives
$$
 Z(\varnothing)\ge m^{6V}e^{-48V}(\beta^{-3/2}/16)^{3V+1}.
$$
For the numerator choose a time axis transverse to the removed plaquette plane. All three temporal plaquette orientations keep their full coupling. Drop the other weights, bound the Pfaffian by $(8+m)^{6V}$ and integrate the $3(N-1)N^3$ independent open-chain plaquettes. Their common one-face Haar integral is at most $4\beta^{-3/2}$ by the radial sine integral. Thus
$$
 Z(\mathcal O)\le(8+m)^{6V}(4\beta^{-3/2})^{3(V-N^3)} .
$$
The uncancelled power after taking the $V$-th root is $\beta^{(9N^3+3)/(2V)}$, uniformly bounded at $\beta=4\log N$. Equations (2) and these two bounds yield $Z(S)/Z(\varnothing)\le C_m^{|S|}$. [Open-chain integration](absolute_weight.md)

For a mixture of fully tilted orientations the pointwise upper bound $(8+m)^{6V}$ suffices even if every plaquette weight is removed. The same denominator bound gives $L=C_m\beta^6$ in (2a), after increasing $C_m$, since $(9V+3)/(2V)\le6$.

Changing the spin signs leaves the first $N-1$ coefficients of the full hopping trace logarithm unchanged, since each closed walk of that length has zero winding. The norm of each directional spin-projector hop is one. The difference of any two order-$j$ hopping traces has magnitude at most $24V4^j$. The half-log determinant with mass factor $4+m$ gives the stated pointwise bound $d_N$ on the log Pfaffian ratio, uniformly over all links. Normalizing the two positive measures incurs at most $e^{2d_N}$. This also holds on pushing forward to adjoint links, since the Pfaffian is constant on each center fiber in either spin structure. By joint Markov on the all-antiperiodic positive sea, every fixed set of $\ell$ faces of one orientation obeys
$$
 \Pr_m(\operatorname{tr}U_f\le0\ \text{for all those faces})
 \le e^{2d_N}(C_m e^{-\beta})^\ell .                             \tag{3}
$$
Each nonpositive trace contributes at least one to the tilted action sum. More generally, for an arbitrary set $S$ of any orientations, joint Markov applied directly to its energy sum in (2a) gives
$$
 \Pr_m\left(\sum_{f\in S}(1-\tfrac12\operatorname{tr}U_f)\ge |S|\right)
 \le e^{2d_N}(C_m\beta^6e^{-\beta})^{|S|}.                          \tag{3a}
$$

### Conditional replica exchange on the physical gauge fields

Given the same adjoint field sample two independent center lifts from its Wilson conditional distribution, then integrate the adjoint field with its physical positive-mass marginal. Both replicas separately have the unrestricted original sea law. Let $D$ be the support of their plaquette-sign difference as a two-cochain modulo two. Its two-cochain is exact since it is the coboundary of the relative link signs. For a connected component $C$ in the common-cube graph, $D$ restricted to $C$ is closed: within a cube all differing faces belong to one component. If $|C|<N^2$, this restricted cochain is exact by its six coordinate-torus periods. Swapping the two plaquette sign configurations on $C$ thus preserves realizability. It is an involution preserving $D$, the product of the two conditional Wilson weights and the multiplicities of the center link lifts. This proof holds at every adjoint field; the signs of individual local Wilson coupling coefficients in a chosen representative do not enter. [Exactness and component counting](center_covariance.md)

The conditional covariance is one half of the conditional mean of $(\xi_f-\xi_f')(\xi_g-\xi_g')$. If $f\notin D$, this product vanishes. A component through $f$ of size less than $k$ excludes $g$, so the swap negates the integrand. Therefore the mean absolute conditional covariance is at most twice the joint probability of a component of size at least $k$ through $f$. There are at most $80^{k-1}$ connected rooted sets of $k$ faces to test. For any one such prescribed set $S\subset D$ the corresponding fundamental plaquettes in the two replicas satisfy $U'_h=-U_h$ at every $h\in S$. Their two energies add to precisely two for each face. Denote their two energy sums on $S$ by $E_1,E_2$. Then $\mathbf1_{S\subset D}\le e^{-\beta k} e^{\beta(E_1+E_2)/2}$. Cauchy–Schwarz in the joint replica law bounds the expectation of the last exponential by the common single-replica moment $\mathbb E_m e^{\beta E_1}$. The winding comparison and (2a) give $e^{2d_N}(C_m\beta^6)^{k}$ for this moment, proving (1). The Cauchy–Schwarz improvement of the prefactor was supplied by the packet's distinct scope reviewer. The left side estimates the residual center covariance at a fixed adjoint field averaged over that field; variation of the conditional means with the adjoint field is a separate term in an unconditional covariance.

The same logarithmic rate survives a decreasing sequence of positive sea masses. In the lower pressure comparison use the stronger integrated bound $Z(\varnothing)\ge(1+m)^{6V}Z_{\rm g}$, valid for all-antiperiodic shifts by positive canonical transfer comparison and the leading Pfaffian coefficient. Then the constant $C_m$ in (3) and (3a) may be chosen common to $0<m\le1$. If $12\log N/N\le m\le1$, monotonicity in $m$ gives
$$
 d_N\le C\,\frac{N^4}{\log N}
 \exp[-N\log(1+3\log N/N)]\le C'\frac{N}{\log N}
$$
for large $N$, by $\log(1+x)\ge x-x^2/2$. The factor $2d_N/[(t-1)\log N]$ tends to zero even here. Thus the upper rate $-4$ holds also along these masses approaching zero. [Canonical partition comparison, equations (5)–(7)](../../b08_relative_transport_20261128/plaquette_control/sources/wilson_mass_normalization.md)

### The original normalized Ward rows

Expand any one of the six original point-source rows into complete fundamental clover leaves before taking its physical expectation. On an adjoint exterior the gluino propagator is fixed. For a pair of leaves $f,g$ each coefficient acquires precisely $\xi_f\xi_g$. Replacing its conditional mean by the product of the two conditional means leaves an explicit error given by the same original coefficient times $\operatorname{Cov}(\xi_f,\xi_g\mid\operatorname{Ad}U)$. Signs from a change of fundamental representative cancel between this covariance and the two reference leaf vectors. The replaced expression is therefore intrinsic to the same physical adjoint marginal. Denote the maximum of the bounds (1) over these separated pairs, clamped above by one, by $b_N$.

Each reference leaf vector is uniformly bounded. Each of the $N^3$ sink sites has a bounded number of spin traces and ordered leaf pairs, and the centered difference has total absolute weight one. The full inverse has norm at most $1/m$ and its mass derivative has norm at most $1/m^2$. The center conditional law is mass independent, whereas the normalized adjoint marginal has score $\tfrac12\operatorname{Re}\operatorname{Tr}D_m^{-1}$ minus its physical expectation. Its absolute value is at most $12V/m$. Thus the errors in a physical row and its mass derivative are respectively at most
$$
 C N^3 m^{-1}b_N,\qquad C N^3(1+12V)m^{-2}b_N .
$$
The magnitudes of either original or replaced row and its derivative obey the same bounds with $b_N$ replaced by one. Telescoping the ordered two-history products gives errors at most $C N^6m^{-2}b_N$ for each normalized numerator and denominator, and $C N^6(1+12V)m^{-3}b_N$ for each first derivative. All these errors have logarithmic upper rate $-4$ in the preceding fixed or decreasing mass regimes. The products of the conditional means still enter with their full dependence on the exterior, spin projection and fermion propagator.
