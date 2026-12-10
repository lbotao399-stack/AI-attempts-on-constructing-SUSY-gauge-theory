# Independent AI audit: planted four-edge price, with a sharper square boundary

D06, Issue #300 / PR #303, human operator Renko6626, native Dot Astra independent reviewer, not outside or human refereeing. Same original Wilson–Majorana AP ensemble, calendar and signed normalization, frozen criterion and R121 inputs as the author; parent PR input f644b98f03e5349847554c022d3209b81f62e035. Reviewed temporal122.md `10432944961d05af15cff8e53dbaf5e445a4510c`, Temporal122.lean `d4456b7125e1a1b36999fcce7171cb2252aeae5e` and verify_temporal122.py `317944f41a715dc335a603fd54c4778b76edc728`. **PASS** for the improved original raw tail and consequent complete compatible hard V bound in the stated proof-admissible δ regime. An independent, different Green-function computation below tightens the cofinal uniform fugacity threshold; neither approach prices the numerical range of the J-site lemma.

**Physical and combinatorial audit.** On the stripped true NB paths (before any temporal reallocation), after a bounded offset each leg's failed occupancy is >tℓ, t=δβ−O(1). Sum them to >2tℓ. The vertex/edge convention uses unoriented multiplicities over the entire tuple. A repeat of an edge in a four-step NB block would require a cycle of length <4 or backtracking; after a complete square the first edge could be crossed again only in step five. Exactly ∑ d_e²=∑_(step i) d_(e_i), including across different original legs. At most 3J leftover *positions* each have multiplicity ≤ℓ. Some connected block H consequently has total occupation >8t−12J; it need not be an elementary square. Enumerating H costs only a polynomial number of anchored locations because the genuine linked starts and bounded stencils lie in the enlarged support ball. This counts coefficients, never an actual gauge-field event.

The matrix is a positive-time UNKILLED Green function on the eight oriented states. Every selected-time subset in the binomial expansion has unique gaps; unselected H visits in a gap are allowed. This gives the factor λ−1 rather than λ. The geometric argument works without a small one-step norm; in fact some open templates have one-step norm >1 at λ=6.94. Original stopped temporal expansion and bounded-rank contacts are unaffected: the new estimate is at q=.13669, not just at the actual unmodified s, and the stopped binomial term uses s(1+1/20000)<q before trying to square. The positive-law Hölder gain and literal signed/affine/overlap restoration are exactly the earlier R121 argument, not any probabilistic statement about these NB kernels. For g=0 the direct raw-sup R118 transfer suffices. The powers 64 log(λ)δ and 8g separately account for a squared norm and β=4 log N. Spatial Parseval is only used after the original compatible positive representative and the screened crossed-loop row is restored. This neither proves a numerical site cap nor a bound on the entire D06 soft sector.

## Independent exact calculation through ordinary vertex Green functions

For q=13669/100000, on the degree-six spatial torus let S,T map directed edges to vertices by their tail and head incidence, J reverse an edge, B=TᵗS−J the NB adjacency, A=STᵗ the ordinary vertex adjacency, and L=(1+5q²)I−qA. Here J is a reversal permutation, not the physical J multiplier. Put Z=I+qJ. Since J²=I, Z⁻¹=(I−qJ)/(1−q²). The rectangular incidence identities SJTᵗ=6I and STᵗ=A give I−qSZ⁻¹Tᵗ=L/(1−q²). Direct multiplication (ordered Schur identity) gives
```
(I−qB)⁻¹=Z⁻¹+q Z⁻¹ Tᵗ (I−qSZ⁻¹Tᵗ)⁻¹ S Z⁻¹ .
```
These inverses exist by 5q<1 and 6q/(1+5q²)<1. For directed s=(a,b), r=(c,d) and G_v=L⁻¹, this gives their exact positive-gap entry
```
 G_H(s,r) = [1_(s=r)−q 1_(s=reverse r)]/(1−q²)−1_(s=r)
           + q/(1−q²)[G_v(b,c)−q G_v(a,c)−q G_v(b,d)+q² G_v(a,d)] .
```
This is independent of the author's oriented NB recursion and its empirical suffix maximum. G_v itself equals (1+5q²)⁻¹∑_(k≥0) α^k A^k, α=q/(1+5q²). At a displacement with sorted absolute coordinates x_i, ℓ₁=Σx_i, the k-step coefficient on the cover vanishes unless k=ℓ₁+2s for an integer s≥0. Otherwise it equals
```
 Σ_(n1+n2+n3=s) k! / ∏_i [n_i!(n_i+x_i)!].
```
This counts all ordinary lattice paths by their signed coordinate tallies. For the 76-term cutoff through k=76, sufficiently large equal periods (>160 suffices) ensure no periodic image contributes for these template displacements. The absolute remaining tail of each directed entry, including after the signs in its four vertex terms, is at most
```
 E= q(1+q)² /[(1−q²)(1+5q²)] · (6α)^77/(1−6α) <1.6×10⁻¹⁰,
```
uniformly on these tori. The finite degree opening bound does not assume periodic tails vanish.

Round the true per-entry intervals [G_approx−E,G_approx+E] outward at 10^-12, with integer arithmetic. On all four closed-square templates the maximum upper row sum is <1/(6.9495078−1) and minimum lower row sum >1/(6.949508−1). On the 121 open four-step templates the maximum upper row sum of the **sixteenth power** of 9 G_H is <.76. These are exact rational comparisons, not fitted eigenvalues; the lower-row criterion is enough for divergence by iterating the all-one column. Thus:

* At the same q the actual all-template estimates and resulting physical hard V exponent hold with **λ=6.9495078** on the cofinal calendar. On the real square unconditional fugacity at **λ=6.949508** already diverges, bounding the characteristic template threshold to a width of 2×10⁻⁷ (without deciding equality at its endpoint).
* If the hot witness with m_H>8t−12J can be chosen among the **open** four-step templates, that restricted raw tail costs poly(β) exp(−8 log(10)δβ). One may define the subset by existence of such a contiguous open template on any original leg, which is reversal-invariant. The complement of this classification within the failed-spend class necessarily has a hot square, by the original capture. There is no claim that every hot square tuple has a hot open template, or that this stronger open-class bound gives the stronger exponent for the whole physical source.
* The obstruction at the displayed larger tilts is ONLY to the unconditional planted-square moment at this q. It is not a lower bound on the absolute filtered high–high sum after its retained-shape cut, still less a counterexample to Wilson V. Optimizing a different q, using actual signs/contacts or a different occupation statistic remains possible.

**Replayed.** Original strict native Lean 4.36 `lake env lean -t0 -DwarningAsError=true` passed 9 declarations; author Python passed with cube upper bound 49815447/50000000. Reviewer strict TemporalReview122.lean passed 5 finite declarations (ordered resolvent multiplication, scalar gap, exact uniform tail upper margin and algebra), only standard propext/Classical.choice/Quot.sound or fewer. `python3 -I -B verify_temporal_review122.py` passed independent degree-76 exact ordinary-walk multinomial calculation on all 125 templates, with outward endpoint and open-class block certificates. The finite artifacts do not formalize the Wilson state, soft/stress Ward or full D06.
