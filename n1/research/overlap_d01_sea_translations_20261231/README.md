# A signed response at every prescribed nearest neighbour

[Main theorem](SeaTranslations/Result.lean) · [Reality](SeaTranslations/Reality.lean) · [Site and spin](SeaTranslations/SpinEquality.lean) · [Axis exchange](SeaTranslations/Direction.lean) · [Open paths](SeaTranslations/Paths.lean) · [Replay](REPLAY.md)

The [neighbour response estimate](../overlap_d01_neighbour_response_20261230/README.md) gave a choice of one link and spin at each stage. Here **every** site, direction and Weyl index gives the same complex colour singlet. This common number is real and strictly negative. The two endpoint colours may also be set in advance.

## The measured value

Fix the original four-antiperiodic stage $s$ with side $n\ge2$ and $0<m=a_{\rm lat}\rho\le1$. Write $S_{x\mu l}$ for the [ordered colour singlet](../overlap_d01_neighbour_response_20261230/SeaHopping/Singlet.lean) divided by the original vacuum integral and by three. There is one real $A_s$ such that
$$
 S_{x\mu l}=-A_s\quad\text{for every }x,\mu,l,\qquad
 A_s\ge
 \begin{cases}
 1/50 & n=2,\\
 1/32 & n\ge3.
 \end{cases}
$$

Let $i$ be the unique nonzero column of row $l$ of $\gamma_\mu$. Take the fixed bare rows $e_{x+\hat\mu,i,b}$ and $C\overline{e_{x,l,a}}$, with the original dressing in the operator read. Set $r=R_{ab}(U_{x\mu})$ for the real adjoint entry and $\lambda=(\gamma_\mu)_{li}\,\mathrm{seam}(x,\mu)$ for the [known unit phase](../overlap_d01_neighbour_response_20261230/SeaHopping/Neighbour.lean). For the signed reading $V$ of this one pair the [simultaneous identity](SeaTranslations/Sign.lean) is
$$
  \lambda V(r)=-A_s/3,\qquad
  \lambda V(2\mathbf 1_{r\ge0}-1)=-A_s/2,\qquad
  \lambda V(\mathbf 1_{r\ge0})=-A_s/4.
$$
Thus the continuous polynomial probe has modulus at least $1/150$ on side two and $1/96$ on every larger side. The bit and the event attain the respective disk and event bounds for the full link. The exact spectral height on its own gives zero. The equalities hold for every one of the nine colour pairs.

A second application concerns the [dressed return along an open path](../overlap_d01_open_endpoint_20261230/README.md). The coordinate price $B_s(j)$ is independent of the entire slot $j$. The [same lower bound](SeaTranslations/Paths.lean) $B_s(j)\ge m g(n)$ holds at each prescribed slot, with $g(2)=4/597$ and $g(n)=2/199$ for $n\ge3$. For every open walk from this slot to a distinct site, the polynomial probe on the return pair reads $B_s(j)/3$ in modulus. The full path and height record has disk optimum $B_s(j)/2$ and positive-event optimum $B_s(j)/4$. These return-pair estimates scale with $m$.

## Proof

1. **Keep the charge form.** Let $X$ be the Wilson matrix and $\chi$ the grading. The exact series for $2D-I$ is $X/16$ times the binomial series in $I-X^*X/256$. This follows from $(\chi X)^2=X^*X$. Hence [unitary conjugation of $X$ suffices](SeaTranslations/Series.lean) even when the grading changes sign. The algebra equivalence takes the entire sum to the transformed sum. For a unitary $V$ satisfying $\overline V C=CV$, the change in $C D_m$ is congruence by $V^*$. Calibrating that congruence on $C$ itself proves [the ordered determinant factor is one](SeaTranslations/Orientation.lean). This keeps the Pfaffian phase even where the Pfaffian vanishes.
2. **Read only on the support.** The [matrix reading](SeaTranslations/MatrixRead.lean) integrates $(BK)_{jj}$ with the original sea weight and divides once by $Z$, where $K=D_m^{-1}(I-D)$. The inverse comparison uses the two inverse identities only where the weight is nonzero. If row $j$ of $V$ has support in the singleton $\{k\}$, its weight is a unit phase by unitarity. The diagonal entry moves to $k$ with [no phase left](SeaTranslations/Slot.lean). Take $B=I$ to read the real coordinate price, or $B=\gamma_\mu T_\mu$ to read $-S_{x\mu l}$.
3. **Sites and spin.** The free shift with its [antiperiodic seam](SeaTranslations/Seam.lean) conjugates every covariant shift to the translated one. For reflection in axis $\nu$ use $x_\nu\mapsto-1-x_\nu$ modulo $n$. The reversed link starts at the reflected far end. Its [seam test](SeaTranslations/ReflectionSeam.lean) is unchanged. Haar invariance covers precisely the inverted links. For incident faces change the corner of the reversed plaquette before reindexing, preserving the [full collar](SeaTranslations/Corners.lean). On spin use $i\chi\gamma_\nu$. Both the longitudinal difference and its gamma matrix change sign. To compare spins at a given forward direction $\mu$, use only $\nu\ne\mu$. Among these three reflections there is one with row permutation $(0\,3)(1\,2)$ and one with $(0\,2)(1\,3)$. They [act transitively](SeaTranslations/SpinSlot.lean). A separate global colour cycle identifies the coordinate prices.
4. **Directions.** For the exchange of $i$ and $j$ use the spin normal $(\gamma_i-\gamma_j)/\sqrt2$ in place of $\gamma_\nu$. This can mix spin rows. First [sum the diagonal readings](SeaTranslations/Trace.lean) and use trace invariance. By the previous step the sum is the number of slots times a single value. Cancelling that cardinality compares the specified readings. The [gauge weight](SeaTranslations/AxisDensity.lean) is preserved because its square is the product over both orders of all distinct axis pairs, and it is nonnegative.
5. **Reality and sign.** Reflect along the measured axis. This takes $F_\mu=\gamma_\mu T_\mu$ to $-F_\mu^*$ at the new configuration. The [chiral trace identity](../overlap_d01_neighbour_response_20261230/SeaHopping/Forward.lean) takes the negative adjoint contribution to the complex conjugate. The integral and $Z$ preserve this relation. Thus $S_{x\mu l}$ is real. Apply the earlier signed mean bound and the endpoint identities to get the table above.

## Relation to the existing lattice symmetries

The [lattice moves package](../lattice_moves_20261230/README.md) proves translation of smeared words and complex conjugation under reflection with word reversal. Compare its [Haar inversion](../lattice_moves_20261230/LatticeMove/HaarFlip.lean) and [reflected links](../lattice_moves_20261230/LatticeMove/Reflect.lean), introduced in `2ac5fd683bc44361f0438ddc105fcd0868172cd8`. Here the reflection is centred on a link, acts complex linearly and preserves the fixed order of the bare probes. The proof uses the existing sea-row dependencies directly. It also treats arbitrary coordinate interchanges. No assumptions on continuum or coarse-grid symmetry enter.

These are finite-regulator statements on the positive sea trajectory. The signed hopping result concerns one lattice spacing. It makes no claim at a fixed nonzero physical distance, at strictly zero sea mass or for a continuum condensate. Gauge invariance is for the colour contraction. A single recorded matrix entry depends on the endpoint frames.

Adjoint overlap construction [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Direct input `9fe1613f3c75b9c4ca94fae63d93731e55200868`. Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra to derive, implement and check the proofs. No status or scoring change requested.
