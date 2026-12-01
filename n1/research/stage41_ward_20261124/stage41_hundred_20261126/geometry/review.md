# Independent review of the full compact flat cover

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `/root/locality_review`, for Li Botao. This is a distinct AI review, not human refereeing or formal verification. The reviewer did not prepare the theorem or its verifier.

**Decision: accept the stated bounded theorem.** The all-period geometric estimate, the explicit ambient full-flat cover, and the unnormalized signed source and mass-derivative tail follow with the displayed constants. No unresolved mathematical defect was found in that scope. This acceptance does not establish a normal-coordinate Haar atlas, a normalized finite-coupling Ward budget, a cutoff-uniform trajectory, or completion of B08.

## Reviewed versions

The reviewed source includes the constant-field sharpness argument (11a) and the explicit normalized integer-grid axis net, rather than the earlier packing-net existence argument.

| File | SHA-256 |
|---|---|
| `global_flat_cover.md` | `a0f5cd0f72944a2f6b88755c0b31b803a307b85eb4c821ffa06582e6f9f51e5e` |
| `verify_flat_cover.py` | `00ae11d92f707fa9b17ba394521ab7c5c01a0c766da6026418d601b7949b134b` |
| `flat_cover_verification.json` | `e0369aedd6d13212405c8018243c06374e3a38f41ecf3493bf843b9d5d89fd48` |

The primary prior-source comparison used Guo's `ward_flat_annulus_stratification.md` and `ward_noncentral_complement.md` at commit `6a83c0ae51bc764084a36d3e99eaeb08378e8759`. Those files expressly leave the distance of a general rough field to the complete flat manifold and the global covering problem open. The present ambient cover supplies the former quantitative geometric input while retaining the distinction from their normal slices.

## Analytic checks

1. **Action normalization.** For a fundamental SU(2) plaquette, the operator-norm square of its difference from identity is exactly `2-tr(U_p)`. Thus `S_W/2` is exactly the sum of the squared face errors used by every Cauchy–Schwarz estimate. The factor two is correct.

2. **Rooted gauge and seam paths.** The ordered coordinate paths form a spanning tree. Their parallel transports define a periodic site gauge transformation with value identity at the root. A nonseam appended step is moved through the later coordinate blocks, using exactly `sum_{nu>mu} x_nu` faces. At a seam, its completed length-`N` cycle is then moved through the earlier coordinate blocks, adding exactly `N sum_{nu<mu} x_nu` faces. Each orientation occurs in only one rectangle or strip for that link; its transverse extent is less than `N`. Hence no face is counted twice. Rooted transformations preserve the original root-cycle holonomies and the thermal Majorana seam prescription.

3. **Cycle rectangle.** Moving one full root cycle past another uses exactly the `N^2` distinct faces in their coordinate two-torus. It follows that every pairwise additive commutator of cycle matrices is bounded by `N sqrt(S_W/2)`. The bound uses the whole periodic torus and includes its seam faces.

4. **Almost-commuting SU(2) lemma.** The central-sign branch has squared distance at most twice the squared imaginary length. In the noncentral branch, the additive commutator norm is exactly twice the product of the pivot imaginary length and the other imaginary part perpendicular to its axis. The nearest-circle chord formula then gives the stated square-root error. The cases of zero commutator, zero imaginary parts, and a commutator bound at least two are covered. The chosen commuting matrices are comparison data for the cover; no original field or source is removed from the integral.

5. **Action threshold and strictness.** At `S_W<=epsilon^4/(8N^2)`, the holonomy correction is at most `epsilon/2`, while the tree-gauge correction is strictly less than `epsilon/2` for `0<epsilon<=1`. The contraposition therefore has a strict action lower bound. The integer identities are `8*42^2=14112` and `128*42^2=225792`.

6. **Sharpness.** For the two orthogonal constant-link directions in (11a), every nontrivial plaquette has squared operator distance `4 sin^4(t)`, giving exactly `S_W=8N^4 sin^4(t)`. Root-cycle comparison costs at most `N` times the maximum link error. The two cycle imaginary vectors force the displayed lower bound on that error. This repairs the only clarification requested in the preliminary review: it now proves the field-distance exponent obstruction, not just the intermediate group-lemma obstruction.

7. **Explicit full-flat net.** Rounding a unit axis times `ceil(8/epsilon)` and normalizing changes that axis by at most `sqrt(3)/ceil(8/epsilon)<epsilon/4`; the rounded integer vector cannot be zero. The angular grid contributes less than `epsilon/4`. All commuting quadruples, including all central and noncentral choices, are therefore covered with the stated integer cardinality. Combining this with the geometric theorem at radius `epsilon/2` gives the complementary floor `epsilon^4/(128N^2)`. At the displayed period and radius this is exactly `1/(225792*10^48)`.

8. **Signed source minors and mass derivatives.** Each paired Wilson hop has norm one because its two spin ranges are orthogonal and its covariant shift is unitary, including the thermal seam. On the prescribed complex mass circles the full operator norm is strictly below nine. Compression to any complementary principal matrix cannot increase that norm. The Pfaffian-square determinant identity gives the stated complete-minor bound, also at singular backgrounds and complete saturation. Integrating the absolute value is an upper-bound step on the original signed coefficient, not a replacement of its physical normalization. The cover is mass independent; the radius-`1/2` Cauchy estimate therefore gives exactly the factor `k! 2^k`. The original source gauge coefficients are bounded on the compact link space.

9. **Scope of the measure claim.** Gauge-saturated ambient neighborhoods require no Haar-coordinate Jacobian for this argument: the tail is integrated in the original normalized product Haar measure. The document expressly leaves the normal-coordinate density, overlap control, central and regular contributions, actual signed vacuum division, and the six normalized Ward errors open. Its explicit period dependence prevents an accidental cutoff-uniform claim.

## Independent replay

The reviewer reran the four check functions from `verify_flat_cover.py` in a separate Python namespace, without calling its receipt-writing `main`. Every result and the source hash agree with the root receipt. The separate result is recorded in `independent_flat_cover_verification.json`.

| Exact finite check | Count |
|---|---:|
| Rooted link word identities | 1412 |
| Distinct plaquette swaps | 5676 |
| Root-cycle rectangles | 18 |
| Rational nonabelian field link inequalities | 776 |
| Rational field cycle inequalities | 24 |
| SU(2) quadruples | 180 |
| Central-sign cases | 9 |
| Common-circle cases | 171 |
| Exact centralizer commutator identities | 684 |

These are exact finite rational checks. The preceding analytic argument, rather than the finite sample counts, supplies the all-`N` assertion. No original physical Ward integral was evaluated by this verifier.

## Accepted contribution

The accepted increment is an explicit full-compact distance-to-flat estimate and an exponential action floor outside a finite cover of the entire flat family, with a consequent complete unnormalized source-minor tail. The construction still needs a quantitative normal-coordinate cover compatible with the existing central and regular charts, followed by the signed vacuum-relative channel estimates. Any local progress-count update must be limited to a frozen subpoint that asks for this geometric supplier; it is not an additional construction point.
