# U11 · The joint graph of the four physical supercharges

**Entry point** — `import XuGap.Sprint12PhysicalIntegral` imports the eleven modules in this part. All declarations are in `XuGap.Sprint12`. The common-domain theorem uses the original `JointSpectrum` $T$, a `Superalgebra` $S$ on its smooth domain, and `IsTranslationGenerator T 0 (S.P 0)`. This last input fixes time on the same spectral measure. The argument uses no gap, vacuum uniqueness, new frame choice or separate closed-charge postulate.

## Statement

Write $H$ for the closure of the supplied time generator. Use the unhalved basis of `originalRealCharge851`,

$$
R_{i,0}=Q_i+\bar Q_i,\qquad R_{i,1}=\mathrm i(Q_i-\bar Q_i),\qquad i=0,1.
$$

A subscript “cl” denotes closure from the specified core. Within each representation the time generator, its cuts and its positive square root use the same supplied joint spectrum.

* For each spin index, the chiral charge closure and the reflected charge closure are mutual Hilbert adjoints. Each real closure is self-adjoint. The **column domain** is

$$
\bigcap_{i,b} D(R_{i,b,\mathrm{cl}})
=\bigcap_i\bigl(D(Q_{i,\mathrm{cl}})\cap D(Q_{i,\mathrm{cl}}^*)\bigr)
=D(H^{1/2})=\left\{x:\int E\,d\mu_x < \infty\right\}.
$$

* The closure of the simultaneous column graph equals the graph of the four component closures on this intersection. For two independent vectors in it,

$$
\sum_{i,b}\langle R_{i,b,\mathrm{cl}}x,R_{i,b,\mathrm{cl}}v\rangle
=8\langle H^{1/2}x,H^{1/2}v\rangle .
$$

We use the Hilbert direct sum norm on the four outputs, so the squared graph norm is $\|x\|^2+8\|H^{1/2}x\|^2$. The chiral and reflected outputs are $(R_{i,0,\mathrm{cl}}x\mp \mathrm i R_{i,1,\mathrm{cl}}x)/2$, respectively. The joint zero space is exactly the zero-energy projection range, hence consists of translation-fixed vectors.
* For global vectors $x,y_k$ represented by the supplied section map, membership in the closed word column is equivalent to membership in the four closed fiber graphs almost everywhere. This uses the metric identity, word tests and integer cut intertwining. If zero also reads as zero almost everywhere, the first energy moment equals the integral of the fiber first moments, allowing infinity. The column domain consists of the represented inputs for which this integral is finite. Physical disintegration of the full joint translation measure and identification of the complex charge fields require their own registration.

Individual maximal domains may be larger than the intersection. The polarized formula uses two form vectors and requires no second action of an unbounded charge on either. No claim is made about adjoints of finite-radius complex-profile approximants.

## Proof and Lean map

1. [Cut adjoints](../XuGap/Sprint12CutAdjoints.lean) derives strong exhaustion from the high-energy inequality on the dense core and contractivity. For a formal pair preserving cut ranges, testing an adjoint graph point against a cut vector gives its two coordinates after projection. Strong exhaustion puts the pair in the closure. Conversely the formal pairing persists by continuity. `Pair.exactGraph`, `Pair.closure_adjoint` and `Pair.graph_iff` identify the maximal domains. Uniformly bounded cut images define a bounded functional on the opposite core, giving `Pair.domain_iff` without weak subsequence selection.
2. [Joint form](../XuGap/Sprint12JointForm.lean) uses the existing `Superalgebra.charge_cost` and the parallelogram law. The chiral coefficient 4 doubles to 8. Boundedness of all four squared cut norms is equivalent to bounded truncated energy. A **single** sequence of projected inputs converges in all graph coordinates (`jointClosure`). Contractivity bounds every truncated cost by the limiting cost, giving the supremum identity.
3. [Spectral form](../XuGap/Sprint12SpectralForm.lean) identifies the scalar cut form with the first moment of the actual translation measure by `IsTranslationGenerator.energy` and `JointSpectrum.spectral`. Monotone convergence yields `finite_iff`. [Root operator](../XuGap/Sprint12RootOperator.lean) constructs the partial linear map `half T` by the compatible equations $P_n z=(\sqrt E\,1_{E\le n})(T)x$. It proves density, closedness, positivity and self-adjointness. [Root domain](../XuGap/Sprint12RootDomain.lean) uses the squared-distance identity for nested cuts to construct $z$ for every finite form vector. `halfSquare` identifies the full graph of the square with $H$, including equality of domains. See `commonDomain` and `halfCost`.
4. [Physical words](../XuGap/Sprint12PhysicalWords.lean) bounds the contribution of slice $j$ to the energy by $p_2(x)^2/(1+j)^2$. Summing gives $\langle x,Hx\rangle\le 2p_2(x)^2$ and $\|R_{i,b}x\|\le4p_2(x)$. Therefore approximation at order two alone suffices for the simultaneous graph. `wordGraph` allows a non-injective word map. [Physical joint identity](../XuGap/Sprint12PhysicalJoint.lean) proves `recoverChiral`, `polarized`, `kernel` and `fixed` on the closures.
5. [Direct integral](../XuGap/Sprint12DirectIntegral.lean) proves `Sections.closable` for arbitrary initial partial linear maps that act fibrewise on their starting domains with almost-everywhere closable fibre maps. The L² distance identity gives a common a.e. convergent subsequence for the two graph coordinates. Applied at the vertical axis, fibre uniqueness and faithfulness force the vertical output to vanish. [Fibre graphs](../XuGap/Sprint12FibreGraphs.lean) proves both inclusions using the countably many bounded tests, including `fibreChiral` for an operator and its Hilbert adjoint.
6. [Physical transfer](../XuGap/Sprint12PhysicalTransfer.lean) requires agreement on individual raw words and intertwining of the integer energy projections. Applying the subsequence argument to word approximants yields the fibre action on each projected input. This **derives** the bounded charge tests (`cutReadOfWords`), then `rawFibreGraph` and `rawFibreDomain`. [Physical integral](../XuGap/Sprint12PhysicalIntegral.lean) integrates the four nonnegative squared cut norms, then applies monotone convergence to the scalar moments. `integrateMoment` and `rawIntegralDomain` supply measurability and the sharp integrability test. The latter theorem does not take closed-graph decomposition as an input.

## Connection and outstanding inputs

At the pin in [SOURCES.tsv](SOURCES.tsv), take the original raw flux packet $K$ and its `K.physicalLower T` as $S$. The time input is the $j=0$ output of `originalU11RawPhysicalGeneratorsFromWords851` with the original derivative. Use `K.read` as $L$ and `fun x => K.graphDense x 2` for `approx`. For `matchWord`, use the four real combinations of the **same lower-frame** word outputs, by `originalRawQ_read851`, `originalRawBar_read851` and the existing lower-frame definitions. The argument does not repeat the Pauli frame calculation. These are interface instructions. The replay imports the formal spectral and charge modules directly and does not compile the separate raw-flux supplier package.

The direct-integral hypotheses specify representatives with a.e. measurable pairwise distances and the L² distance formula. The integral identity also uses that zero reads as zero a.e. A word test may exclude a different null set for each word. The typed fibre algebras and spectral data can be supplied on a common conull base. There is no demand for a pointwise representative simultaneously intertwining every Hilbert vector. No surjectivity of the section map is used. The graph equivalence concerns sections in its image.

The actual selected interacting OS construction, Ward and reflection identities, the same-carrier graph-density and derivative witnesses, the field of sector representations and the individual word and projection tests still need physical suppliers. The input `Superalgebra` is a smooth-core input. This proof does not produce those lattice witnesses, change the score, or close U06 or U10.

The earlier `FieldMatch` files already establish the chiral cut-domain equivalence, real inclusion, real self-adjointness and single-polarization word graphs in their setting. The additional results here include the reverse four-real implication, one simultaneous word closure from order two, the explicit positive square root and polarized form, and the word-to-direct-integral graph and moment identities. The G1815 note was a research lead. The normalization and domain statements above use the fixed primary sources.
