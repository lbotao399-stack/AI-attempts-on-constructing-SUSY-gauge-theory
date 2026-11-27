# The actual antisymmetric B08 source remainder, resolved into near and far transitions
Pinned original physical Wilson–Majorana thermal AP transfer and χ/χ^E full source dictionary: aac65b7e7e20d09d761487254c62fb962c06301c n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md, Eqs4,10,14–18. Full point χ source fixed; spatially summed sink; two complete strips. No spectra or marks of the interacting regulator were invented. N36,t=12 is the concrete diagnostic in prior receipts. No samples/GPU/Git.

## Reflection really routes the two projections to different spectral weights
For Φ=χ or χ^E, let F_i^Φ(r,s) be the *literal* original projected mixed strip product (complete four-spinor, point full χ on right). The physical time reflection of original G_i^Φ gives G_1(N−t)=−G_1(t), G_2(N−t)=+G_2(t) including the thermal AP seam. With w_rs=λ_r^(N−t−2)λ_s^(t−2)/Z and h_rs=λ_r^(N−t−3)λ_s^(t−3)(λ_s²−λ_r²)/(2Z), write w_s=(w_rs+w_sr)/2, w_a=(w_rs−w_sr)/2, h_s=(h_rs+h_sr)/2, h_a=(h_rs−h_sr)/2. At N−t, w becomes w_sr while h becomes −h_sr. Therefore the *complete* original projected sums satisfy:
 
| Row / exact original stencil | Weights |
|---|---|
| c1=G_1^χ | w_a |
| c2=G_2^χ | w_s |
| τ2=∂G_1^(χ^E) | h_a |
| τ1=∂G_2^(χ^E) | h_s |
| s2+2τ2=∂G_1^χ | h_a |
| s1+2τ1=∂G_2^χ | h_s |

This does not assume each physical matrix element is itself reflection-even or -odd. Use the reflection identity on the complete sums first, then truncate w_a/h_a; one cannot deduce the same property for an arbitrarily truncated raw h sum. P=(∂c1)τ1−(∂c2)τ2 is thus a mixed antisymmetric × symmetric contrast. D=c1τ2−c2τ1 compares two antisymmetric factors to two symmetric factors. A signed, independently computed positive c2τ1 greater than a verified |c1||τ2| plus a target reserve would prove D negative; PSD alone does not give that signed product. In particular the two sensitive previous target components τ2 and s2 need anti information, not only the previously proved positive doubled derivative.

## Exact ratio splitting without a false uniform domination
For λ_hi≥λ_lo let r=λ_lo/λ_hi, ξ=(1−r)/(1+r), g=−log r, d=N−2t>0. For each transition:
```
|h_a|/w_s = sinh(g) = 2 ξ/(1−ξ²),
−h_s = |h_a| tanh(dg/2) = |h_a| (1−r^d)/(1+r^d),
|w_a|/w_s = (1−r^d)/(1+r^d) ≤ min(1,d ξ).
```
Equal eigenvalues give h_a=h_s=w_a=0 exactly; never form 0/0. Choose cutoff ρ∈(0,1), near r≥ρ and far r<ρ. Then the near anti derivative is controlled by a positive **first** gap moment and far by a symmetric-slope Gram:
```
|h_a|_near ≤ k_N ξ w_s,             k_N=2/(1−[(1−ρ)/(1+ρ)]²),
|h_a|_far  ≤ k_F (−h_s),            k_F=(1+ρ^d)/(1−ρ^d).
```
For c1 use d ξ w_s near and w_s far. This specifically removes the earlier blow-up as r→1 by moving the near part to the first gap moment; the symmetric-slope near weight had a second gap and could not dominate it uniformly. At exactly t=N/2, d=0 and the rule does not divide by symmetric slope there.

A computable, possibly much sharper direct remainder is (2 ∑_{unordered pairs} h_a(r,s)[F_i(r,s)−F_i(s,r)]/2) with a declared orientation per pair. Enclose this using actual anti-source overlap; proof of a zero anti-overlap indeed deletes that pair, unlike small level separation by itself. Alternatively, for inclusive near transition sums in the complete physical Hilbert space let E_A^N=∑ ξ w_s |A|² over spin/components and E_refχ^N analogously. Far E_A^F weights −h_s. The normalized magnitude of possible omitted anti derivative is at most
```
2 k_N sqrt(E_A^N E_refχ^N) + 2 k_F sqrt(E_A^F E_refχ^F),
```
by the two-projection Hilbert-Schmidt bound, requiring actual weighted source norms (or a proved tail envelope). A and refχ are the original marked strip components, not an invented electric probe or an unpaired nonlocal state. If the actual spectral ratio uncertain across cutoff, a residual receipt must bind it to a certified bin or keep a separate directly bounded ambiguous bin counted once. Need complete tails, including any channels not present in a finite lists; no hidden normalized mass assumption.

## What would count as actionable source receipts
At N36,t12 example fixed cutoff ρ=.99 gives k_N≈2.000050505 and k_F≈16.60328955. For the earlier same-source normalized sensitive 7.5e−8 diagnostic tolerance, allocate ≤2.5e−8 each to omitted τ2 and omitted ∂c1 (since s2=∂c1−2τ2). If each derivative's near/far budgets split evenly, sufficient measured sqrt source-moment products are ≤3.1249211e−9 near and ≤3.7643143e−10 far; these are targets, not measurements. A direct signed anti-overlap enclosure may be much better than this CS budgeting and may provide an orientation (absolute magnitudes never do).
 
Minimum input lineage: actual frozen β_W and same bare mass chart (or explicit moving-chart proof); original physical positive transfer/Z with full Gauss projection; both exact marked sink strips χ,χ^E + full point χ with spin/ordering normalization; independently checked ratio bins with multiplicity/coverage; signed anti differences or both condition-matched physical/reflected source diagonal moment enclosures for near/far, plus tail and uncertainty across mass. The symmetric projection still needs signed mixed rows for actual c2,τ1,s1; part of the positivity budget cannot be imported by pretending mixed Gram entries PSD. All six original χ-column raw entries (or equivalent stencil data) and common signed Z remain the B08 obligation. A generic Pf-signed exterior gauge mask is not asserted to have the same positive transfer or these reflection identities absent independent closure/transfer proof. No receipt for any real original near/far overlaps currently present.

Replay `python3 -W error -B check.py > cut.json` with the pinned original proof. Auxiliary exact rational finite spectra check reflection/swap, gap identities, ratio bounds and projected residual Cauchy algebra; they are not inferred physical eigenvalues.
