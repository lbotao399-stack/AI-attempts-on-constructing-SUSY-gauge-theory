# Buffered reflection through the joint gauge and Majorana block

Wilson–Majorana C14/C18, Li Botao and OpenAI Codex, input `2f2e1de` on PR #268. The November chiral proof `soot_pole` transports a reflected product by establishing support, reflection covariance and multiplication on separated supports. Its `polar_onward` then iterates positivity. Below the corresponding three properties are proved for the centered Wilson–Majorana average and tagged compact gauge kernel. The corresponding massive-QCD pullback is the declaration [`prices`][prices]. The physical reflection uses the original antilinear reversal of Grassmann words. [Chiral source, lines 26–63][chiral] · [Native transfer][transfer]

## Pullback of a marked half

At each step let the odd subdivision ratio be $L\ge3$ and the patch order be $J$. Use an admitted gauge kernel with its actual `Branches` hypotheses. Given the fine links, each coarse site draws its frame tag with its normalized site law. Given these tags, each coarse edge draws its predictor and compact noise with its conditional edge law. Edges meeting at a site share its tag. For any set of observed edges only their endpoint tags and edge draws need to be kept, since every unobserved conditional law integrates to one. Thus two observed edge sets with disjoint endpoint sets have independent draws conditional on the fine history. The factorization applies also to bounded Borel functions by product integration. [Conditional edge density, `density_parts` and `perLink_mass`][tags]

The gauge kernel reads frame paths inside the boxes of radius $(J+3)L$ about the embedded endpoints. The minimizing frame, where selected, is unique and determined by its scores on these paths. The alternative frame and its eligibility depend on internal routes and faces. The straight connector runs from a common offset in one endpoint box to the same offset in the other. Therefore in the normal coordinate its entire fine footprint lies within $(J+3)L$ of the interval between the embedded endpoints. The density is equivariant under affine signed reflections by reindexing the site and bond tags and reversing oriented edge noise where required. [Gauge footprint][patch] · [Tagged kernel][kernel] · [Equivariance under signed lattice symmetries][cov]

In the Majorana part the output field is the transported linear mean $B\lambda$ plus independent normalized Grassmann noise at each output site. Here $B=L^{-1/2}Q_L$ and the site-diagonal noise has contraction $c_L C_c^{-1}$. For ratio-three substeps or their prescribed composition, paths stay in the final centered cell; the full color matrix $c_L$ uses suffix products of the same transports. A cell and its reflected cell have identical path weights by the reflection bijection on shortest paths at each elementary stage. If a composed Gaussian is evaluated on a realized intermediate gauge history, use that history's means and contacts. The gauge integral then mixes the resulting polynomials. [Original centered kernel and accumulated contact, (1)–(9)][fermion]

Choose aligned link reflections. If the coarse normal coordinate reflects as $X\mapsto s-X$ modulo the coarse period $M$ with $s$ odd, the fine reflection is $x\mapsto Ls-x$ modulo $LM$. For the antiperiodic normal spin, in representatives $0,\ldots,LM-1$ its seam lift on the fine field is $(-1)^{\lfloor(Ls-x)/(LM)\rfloor}$. At the embedded root $x=LX$ this equals the coarse lift $(-1)^{\lfloor(s-X)/M\rfloor}$. Along a lifted path the two endpoint signs supply exactly the change in its spin transport, including at the far seam. Site covariance uses the square of the endpoint sign. Transverse spin signs are carried unchanged.

In the inherited spin basis let $R_\mu=-C\gamma_\mu$ for reflection with normal $\mu$, up to the global sign of the seam lift. Choose the chronological lift of the native transfer when writing $(\Theta F)G$. In the equivalent convention with $G\Theta F$ chronological, multiply the reflected odd generator by $-1$ when exchanging the two halves: equal-parity odd words exchange with a minus, and mixed-parity readings vanish. The contact identity
$$
 R_\mu C^{-1}R_\mu^T=-\overline{C^{-1}}
$$
cancels the sign of reversing a contracted pair. The contact's color matrix is real, spin independent and carried to its reflected site. Hence taking the conditional noise moment of any reversed word gives the reflection of its moment. Since the noise is even and site diagonal, averaging a product of words on disjoint cells factors in its original order for both parities, retaining every coincident contraction within each word.

Include every fermion site and both endpoints of every observed gauge edge in the support. Measure the normal distance from the support to **both** bounding link planes in lattice units. If it is $s_c$ in the coarse half, the two footprint bounds give a fine distance at least $L(s_c-J-3)$. For $J\le J_{\max}$, $s_c\ge 2(J_{\max}+3)+2$ and $L\ge3$, this is at least $s_c$. Thus the complete fine dependencies stay in the same open half at every earlier stage. The corresponding reflected dependencies lie in the opposite half. This is an explicit sufficient buffer.

Write $\mathcal P^*$ for conditional evaluation of a coarse observable using the actual normalized kernels before the fine integral. For two supported half-words $F,G$, the tag and noise factorizations and reflected change of variables give, in the original word order,
$$
 \mathcal P^*((\Theta F)G)=(\Theta\mathcal P^*F)(\mathcal P^*G).
 \tag{1}
$$
Apply (1) successively at each step and keep the entire pulled-back word. Its physical expectation is the original signed expectation by unit normalization. For antiperiodic normal spin, the open-half transfer amplitudes $A_i$ of a finite family of gauge-invariant pulled-back words give the Gram
$$
 G_{ij}=\frac{\operatorname{Tr}_{\rm phys}(A_i^\dagger A_j)}
                   {\operatorname{Tr}_{\rm phys} T^N},\qquad G\succeq0 .
 \tag{2}
$$
Here $N$ is the fine period, the normal transfer $T$ includes the other prescribed spin signs and $m>-1$. The bare transfer statement extends to bounded Borel link coefficients of finite words: approximate the coefficients in the half-slab integrals by bounded simple functions on products of link sets, use the coherent adjoint word by word and pass to the limit by dominated convergence at fixed cutoff. The cut buffer places marked links strictly away from the two closing planes. This proves finite positive-time transport for the actual averaged fermions and the joint tagged gauge observables. All terminal gauge links are integrated against the physical law. An earlier time-first forest calculation proves the corresponding property for its own kernel and scalar contact. [Earlier terminal source transfer][prior] · [Full coherent source transfer][coherent]

## A local estimate with the physical spatial spin signs

Consider a complete gauge-invariant **even** test supported inside a coarse box of side $\ell$ with the preceding buffer at every face. Suppose the coarse period is $M=2^k\ell$ for $k\ge1$, and let $w$ bound the supremum in the coarse links of the test's blade coefficient norm. For a periodic spatial normal, the pulled-back pairing instead has a fermion parity in its trace. Put that seam on the closing cut; the interior pullbacks are identical for the two normal spin choices. The [sharp absolute comparison](spatial_reflection_seam_test.md) gives
$$
 |\omega_P(G)|\le (Z_A/Z_P)\,
       \omega_A((\Theta G)G)^{1/2}
 \tag{3}
$$
for such a half-word, where $\omega_P,\omega_A$ are the corresponding normalized joint coarse functionals and $Z_P,Z_A$ their fine partitions. At an already antiperiodic normal the same formula holds with ratio one. Reflection acts by signed permutations and conjugation in the inherited blade frame, with order reversal, so it preserves the coefficient norm.

Double the box by reflecting at an outer link face and multiplying the reflected word by the original. Repeat $k$ times along time and then $k$ times along each of the three spatial axes. During each doubling the unreflected support fits inside the chosen half, with the same buffer at its outer faces, including when the current box length is half the period. Moving an existing seam to a closing cut rephases the word by its inherited site signs, preserving its coefficient norm. A spatial seam is switched only on the first use of its normal. Let $Z_0$ be the physical partition and $Z_i$ the partition after switching the first $i$ spatial axes to antiperiodicity. All four are positive by the original antiperiodic time transfer. Taking square roots at each doubling produces exactly
$$
 |\omega_{\rm phys}(G)|\le
 w\,B^{6\ell^4}
 \left(\frac{Z_1}{Z_0}\right)^{\ell/M}
 \left(\frac{Z_2}{Z_1}\right)^{(\ell/M)^2}
 \left(\frac{Z_3}{Z_2}\right)^{(\ell/M)^3}.
 \tag{4}
$$
Here $B^{6M^4}$ is any proved unit-radius integrated coefficient bound on the fully antiperiodic coarse density. Indeed the final product has $2^{4k}$ copies, its coefficient norm is at most $w^{2^{4k}}$, and its unnormalized coefficient test costs at most the integrated norm times this supremum after division by $Z_3$. The first three seam costs occur after $k,2k,3k$ doublings, respectively. The local mass saturation and return bound used in [the averaged estimate](averaged_signed_source_norm.md) hold with arbitrary transverse spin signs: the one-slice positive spatial matrix still has diagonal inverse bounded by the periodic scalar walk sum. Thus its $B$ applies to the final all-antiperiodic sector on that estimate's domain.

For any even $M\ge2\ell$ take $k=\lfloor\log_2(M/\ell)\rfloor$ and $r=2^{-k}$. Perform the same $k$ doublings per axis, leaving any unused part of the circle empty. Before the last doubling the current interval has length at most $M/2$, so it and its image retain both face buffers. Equation (4) then has $B^{6(Mr)^4}$ and seam powers $r,r^2,r^3$, with $\ell\le Mr<2\ell$. The original fine-theory mixed Cauchy–Schwarz and four-axis replication were proved with the all-antiperiodic partition as the common denominator. The individual powers above arise on keeping the physical vacuum at each switch of the joint coarse history. [Earlier fine-lattice seam comparison][local]

For positive $m$, the spatial seam factors in (4) have a direct fieldwise bound. The full Wilson matrix has Hermitian part at least $mI$ in every spin sector and its charge-normalized Pfaffian is positive. The [one-axis logarithm estimate](coordinate_decimation.md) applies to the whole lattice without holes, with $\delta=m$. When $Nm>1+m$ it gives
$$
 0\le\log(Z_i/Z_{i-1})
 \le 12N^5\bigl(N/(N-1)\bigr)^{N-1}(1+m)^{-N}.
 \tag{5}
$$
The upper bound survives gauge integration because the comparison is pointwise between positive weights. The lower bound follows from the rotated parity trace. At $m=3/(25\log N)$ the right side tends to zero: for large $N$, $\log(1+m)\ge m/2$ and $(N/(N-1))^{N-1}\le e$. Equations (4)–(5) therefore give a local bound with the explicit first actual averaged cost $B$ at positive mass. The $85$ constant in the first-stage calculation applies once its stated mass cap is reached. There is also a negative-mass interval with a proved seam cost. At $g^2=K/\log N$ for fixed $K>0$, the earlier spin comparison gives $Z_3/Z_0\le 1+C\exp[-c(\log N)^2]$ uniformly for $|m|\le1/2592$ and $m\ge-(1-\eta)d_0(4/g^2)$ with fixed $0<\eta<1$, where $d_0$ is that result's positive spectral window. Since each ratio is at least one, the product in the non-dyadic estimate is at most $(Z_3/Z_0)^r$. This gives a local bound uniform in the terminal side at each fixed admitted block scale on their common mass interval. [Signed spin window, equation (1)][spin]

At the unrestricted negative Ward endpoint, (4) isolates the remaining partition-ratio estimates in the original measure. The negative-square witness rules out dropping those costs from the general pair comparison. The volume/continuum limit and the signed Ward endpoint remain open.

OpenAI Codex internal scope reviews checked the reflection lift, conditional site-tag sharing, Grassmann contacts, support geometry and normalized seam factors. [Exact coordinate, spin and doubling replay](check_buffered_reflection.py)

[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/Reconstruction/Quanta/Lamplight.lean#L26-L63
[tags]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Push/GRID_APPROXIMATION/KernelLocal.lean#L25-L77
[patch]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/RG/Patch.lean#L92-L151
[kernel]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/RG/Block.lean#L32-L73
[cov]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Branch/Covariant.lean#L22-L55
[fermion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md
[coherent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/reflected_terminal_gluino_sources.md

[prices]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Tide/Patron.lean#L22-L28

[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_physical_seam_local_bridge.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/spin_seams_and_thermal_parity.md
