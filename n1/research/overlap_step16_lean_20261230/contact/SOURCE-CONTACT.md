# Fourth pass: exact finite canonical source coefficient and spectator contacts

This is a local Step16 supplier, not a formalization of the original RG transfer or a claimed Step16 solution. The canonical hierarchy (not raw literal Target at coincident profiles) is now the correct recipient of the Products/Translations source prescription.

## Immutable input

- Main `55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d`; owner PR #1639 `bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c`.
- `overlap_schedule_products_dec26.md` blob `6e9b4c707fe61b3e652d119cd70eb058fc749b41`: §§2–5, especially (1), (3)–(5), (8), exactness/locality after (9).
- Its exact cited `overlap_composite_products_dec25.md` blob `cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6` (11), §4: exponent first, ordered coefficient with each label once, full undivided polynomial, SAME original vacuum.
- `overlap_division_scalar_dec24.md` blob `ada8435b94c8e452577f8dfbb943ba1707e3d01c`, §§1–4; `overlap_division_connected_dec24.md` blob `410a60374454c009fc491f795d845805283f7f17` §§1–2; `overlap_division_birth_dec25.md` blob `170603305e81144c98941902622042c53fb9ad61` §1.
- Translations `overlap_schedule_translations_dec26.md` blob `5f988c639db34254db83b538ce41e709b3d2a66e`, (2)–(5), (8)–(9). The final scalar average is of the exponent, not the full moment.
- New source review on PR #2018 head `bee70e8351fc12bc270d724ddf7514c20d38c82b`, `paper/reviews/step15-16-18-actual-volume-chessboard-tempered-source-review.md` blob `76c7b71c09f6ec53c3747c43e0fe9970a7bfae7b`, §§1–5. Canonical V hierarchy on the actual altered hard-two law; fine U|V gauge integration once; literal corrected Target identified only in its fixed-period cut-off **limit** for separated strict-time tests. Coincident extension is canonical. Do not assert literal finite equality, general fine-fiber factorization, or literal coincident convergence.

## Exact analysis of finite-cutoff exponent atoms

At finite period d, start T, fixed p labelled fields, put
```
E = sum_{i,o} J_T^o(i) + sum_{I, |I|≥2,o} D_T^o[v_T^o(I)]
    - sum_{s<T, I, supports/root} W_s^loc(I)
```
as a positive-degree even element of the square-zero labelled source algebra. Each label carries its fixed physical profile and homogeneous source parity. Odd labels anticommute, even labels commute, both square to zero. Each exponent entry has even combined parity. Products (3) specify J_T through lift/inverse and physical conversion (1); (4) defines v_T, never by differentiating the fit. W_s is U_s G_{s+1} + [V_s(G_{s+1})]_I, with actual shared history, masks, centered fine-contact convention, and signs. The singletons subtract full W_s; odd sets and negative-degree even multi sets have no scalar subtraction; supports without a short lift contribute no Wloc.

For each multi-label even set at a short lift centered z, write joint coordinates y=(y_i) and Taylor in the physical standard coordinate directions e_{i,μ}:
```
W_s^loc(I;Phi)
  = sum_{|alpha|≤w_I} W_s( (y-z)^alpha / alpha! ) * (∂^alpha Phi)(z,...,z).
```
Here polynomial input to W_s uses the assigned lift, induced spin signs, actual readout of all prescribed derivatives (and fixed scalar-array coefficients), not a freely chosen point evaluation or norm bound. For product profiles, this coefficient expansion is the product Taylor formula of (8), total degree, the same center for participating labels. The monomial coefficients are numbers; operator-valued multi-label D_T lifts analogously have local coefficients times products of profile derivatives of total order ≤ w_I−w (with physical weight w and the appropriate stencil). A singleton's J and scalar are single-position derivative evaluations (possibly sums over many positions). At fixed cutoffs there are finitely many levels/sites/label subsets/derivative orders; convergent scalar support sums, if represented by infinitely many analytic terms at fixed sites, are collected into the finite-dimensional polynomial readout coefficients, not truncated. This collection requires the source's genuine absolute estimates/readout existence. Root/site and lift dependence remain in each coefficient.

Atomize these finite polynomial readouts into records r with nonempty label block I_r, position x_{r,i}, ordered directions h_{r,i}, actual stripped source operator B_r, and full profile factor
```
a_r(f) = [prod_{i∈I_r} D_{h_{r,i}} f_i(x_{r,i})] • B_r.
```
The scalar/normalization coefficients, the subtraction minus sign, spin transition signs, the source variables themselves and actual stencil are in B_r. For a bilinear or multi-label scalar, its labels share the same location, but no such requirement applies to a singleton or a spectator. Root's actual finite limit is the canonical source, not the raw lattice point-sum. On product profiles this atomization follows mathematically from Products (3),(4),(8) and stated locality after (9), and its original scalar/columns definitions; machine derivation of the actual B_r from the owner source is **not** supplied. Derivatives obtained from total derivative representatives must act on the original profiles as Translations specifies.

Define L on the source/operator algebra by extracting the coefficient of the full ordered word, applying the actual once-only physical conversion (-1)^{b(b−1)/2}, and applying the same undivided microscopic/historical expectation divided by the *integrated source-free* vacuum Z. It is a single complex-linear map, never a product of separately normalized expectations and never configurationwise division. If real physical coefficient extraction is encoded over real scalars, first use its legitimate complexification. For canonical held V/readouts, use the actual same new physical law. Nilpotent E^{p+1}=0 from square-zero sources, every atom has at least one mark; no factor with repeated or absent labels survives full coefficient extraction. For Word w=(r_1,...,r_m), compatible means every label appears exactly once. Then
```
L(exp E) = sum_{0≤m≤p} 1/m! sum_{w∈R^m compatible}
    L(B_{r1}⋯B_{rm}) * prod_i D_{h_{r_{j(i)},i}} f_i(x_{r_{j(i)},i}).
```
j(i) is the unique factor containing i. The sign is inside L on the actual ordered operator word; no independently invented sign and no replacement of L(product) by product of L. This counts all disjoint families of label subsets and all ordered permutations with the correct 1/m!, and preserves spectator correlations in the common interacting integral. If two atoms share a physical site but carry disjoint labels, they are **not** discarded. Repeated source labels are discarded, not repeated positions.

## Exact scoped Lean results

`SourceContact.lean` imports the previous `ContactFourier.lean` and cached calculus; it does not require extra Mathlib builds or import actual unformalized physical arrays.

- `directional_productProfile`, `nestedJet_eq_iteratedFDeriv`, `product_slotDerivatives`, `jointJet_eq_slotDerivatives`: arbitrary ordered directional derivatives assigned to individual external slots of a product profile give precisely the joint Fréchet derivative in the same slot directions, including arbitrary spectator derivatives. Uses chain rule, one-slot product factorization, nested derivatives and the existing Mathlib derivative recurrence. No unproved symmetry of mixed derivatives.
- `pow_sum_orderedWord`, `normalizedExpCoeff_ordered`: noncommutative finite word expansion retaining actual ordered product and factorial. `normalizedExpCoeff_difference`: subtract only the chosen class of atoms; every surviving word contains at least one of that class. This is an exact finite exponential difference, *not* just removing a largest-set term.
- `CompatibleWord` is exact square-zero external-label occupancy, not spatial compatibility. `WordJetData` includes one joint tuple and its ordered slot directions. `WordJetData.toCLM_product` establishes represented product-profile values. `sourceWordContacts` is a finite sum of continuous complex joint Schwartz derivative readouts, with coefficients fixed by the very same base ordered-word extraction L and 1/m!, not arbitrary fitted coefficients.
- `physical_exponent_contact_bridge` explicitly accepts the two physical structural premises `hzero` (incompatible words extract zero) and `hreadout` (true ordered-word profile readout factors with L on stripped atoms and the grouped slot jets). It then proves exact equality of the difference of actual profile-dependent finite exponent coefficients with this finite jet functional on product Schwartz profiles. These premises are the precise machine supplier still missing from actual canonical RG/source integration. No closed claim that they have been formalized for actual B.
- `sourceWordContacts_vanish_strictTime`: supplied `hlocal` says a designated participating multi-label atom has all its marked slots at its own center and at least two distinct labels; gives vanishing on arbitrary joint strict-time Schwartz tests, not only product profiles. The tuple retains arbitrary spectator centers and arbitrary derivative directions. Products locality proves hlocal mathematically after atomization. Absolute finite sum extends by the prior ContactFourier exchange once the smooth Fourier series is supplied; no extra independently normalized factor.

For the actual scalar subtraction difference, **keep every singleton scalar term in both exponents** and designate only |I|≥2 scalar subtraction atoms. If comparing the fully corrected prescription against single-renormalized fields, omit *both* ≥2 scalar and ≥2 nonscalar atoms. For the complete prescribed canonical product, include all exponent atoms, and there is no claim of full partial-diagonal support! Its ordinary product part is not local contact.

For Translations, replace the scalar C by P_N C, creating extra translated scalar atoms weighted by the EXACT microscopic average count M_{0,N}^{−4}; keep same prescribed local centers, derivatives, seam signs. Above applies at finite cutoff to corrected coefficients; comparison with unaveraged exponent includes singleton averaging as well, which must be handled in the single-field baseline. The finite log identity K=log Z and `D=C−P_N C=P_N K−K`, `Zbar=exp(P_N K)` is a separate physical supplier for bounding that correction: finite atomization by itself gives no uniform bounds on C. On odd labels or on subsets with an identity, use actual Translations/Derivatives reduction. The source review explicitly accepts this original prescription, including cutoff-first selected limit; new Lean helper neither changes it nor adds a raw literal equality requirement.

## Counterexamples and blockers

1. Singleton corrections are **not** nontrivial partial-diagonal contacts. For one even label a source algebra polynomial exp(η (J−c f(z))) has extracted value L(J)−c f(z). Omitting the scalar changes it by −c f(z), even on a compact strict-time test (the one-label strict-time condition is vacuous). There is no pair of distinct labels. In two labels the singleton scalar times spectator changes generic separated products. Thus the earlier possible claim that the entire scalar correction relative to the raw product is a sum of nontrivial partial-diagonal jets would be false.
2. Averaging moments instead of the exponent also fails exactly. For two commuting square-zero external sources, take two translation values of C equal to 0 and η₁+η₂, with Zns=1. exp(−average C) has η₁η₂ coefficient 1/4; average exp(−C) has coefficient 1/2. The scalar prescription must use the connected finite log/average identity, not average a normalized word moment.
3. A term carrying marks {1,2} at z times a third mark at y≠z belongs on a partial diagonal, not the full triple diagonal. Replacing its full word value by a product of independently integrated scalar profiles is only valid for the deterministic scalar factors, not general interacting nonscalar spectators.
4. Signs are not recovered from unsigned bounds. W_s must be computed on its original actual signed local polynomial readouts. W(0)=0 and norms alone cannot distinguish two choices of local coefficients.
5. The #2018 review supplies the accepted *mathematical* canonical Fourier/volume argument. To instantiate strict Lean, still construct actual finite atom list R/B_r and suitable algebra/readout (with actual nilpotent source extraction and shared-history full integral, nonzero vacuum) or use exactly the canonical source theorem's typed multilinear bound directly. No equality of arbitrary raw literal coincident Target moments is requested; the legitimate interface thereafter is canonical joint extension, fixed-period equality of selected cutoff limits on original time-ordered literal tests, then the common selected-volume subsequence. No claim of complete Step16.

## Replay
From `issue1655-review/flat-assembled`, pinned Lean 4.32.0 and Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997:
```sh
export PATH=$LEAN_432_BIN:$PATH
set -o pipefail
mkdir -p ../step16-prep/contact/.build
lake env lean --root=../step16-prep/contact -o ../step16-prep/contact/.build/ContactTaylor.olean ../step16-prep/contact/ContactTaylor.lean
lake env bash -c 'LEAN_PATH="../step16-prep/contact/.build:$LEAN_PATH" lean --root=../step16-prep/contact -o ../step16-prep/contact/.build/ContactFourier.olean ../step16-prep/contact/ContactFourier.lean'
lake env bash -c 'LEAN_PATH="../step16-prep/contact/.build:$LEAN_PATH" lean ../step16-prep/contact/SourceContact.lean'
```
All are actual compiler runs; SourceContact reports eight standard axiom audits. Disposable .build is not a research payload. No GitHub or Codex actions; no older locked file overwritten.
