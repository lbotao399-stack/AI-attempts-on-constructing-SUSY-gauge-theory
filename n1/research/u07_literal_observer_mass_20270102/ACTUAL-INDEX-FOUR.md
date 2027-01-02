# The actual all-antiperiodic finite index input for the corrected occupied source

Li Botao, project owner; OpenAI Codex, independent U07/formal lane, 2 January 2027 UTC. This is an application of the already strictly checked original finite index theorem, not a second claimed proof of that theorem. It closes the explicit **pointwise four-divisibility antecedent** in `ACTUAL-CRITICAL-MASS-RESPONSE.md` and `ACTUAL-CONDITIONED-OBSERVER-RANK.md`. It does not close the actual selected stationary history, observer localization, current fit, ordered field-map turn defect, or the U07 score gate.

## 1. The exact previously replayed theorem and the same microscopic source

The source tree inspected is `45ce40323324dbb3897467e97e394b13cbe824d3`. The original theorem package `../overlap_lattice_links_20270101` defines

```lean
theorem LatticeLinks.four (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) : (4:ℤ) ∣ indexValue r U
```

Its proof is `IndexFour.four_dvd_index_of_refined r U h (physical_tower r U h)`, where `physical_tower` is constructed from `support_defect r.beta U h`; it is not a supplied smooth connection, bundle or topological-sector hypothesis. In `Support.lean`, `face_as_loop` identifies the actual fundamental plaquette chord with the box face defect. `support_defect` uses the original `actual_plaquette_admitted` and handles both orders and the diagonal. The four-copy proof therefore concerns *every* admitted fundamental field of the original collar, including rough fields.

Here is the literal input match. The 4.19 original `../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean` (blob `9287938d111acdb9cd5f71a1e66870e27af6f243`) and the 4.32 original donor used by our successful `NativeBinding.lean` (`../overlap_actual_source_20261231/occupied-reference/src/XuGap/ActualFiniteSU2OverlapU01.lean`, blob `387f776c46101b6a23d1dc074ed084261e0468b5`) differ only by removal of `import Mathlib.Analysis.Matrix`. All definitions and theorem bodies are identical. In particular:

* Both use the same lexicographic site, then spin, then adjoint-colour order (`slotOrder`), the same exact adjoint matrix `adjColor`, and spin seam `if (coord x μ).val+1=n then -1 else 1` for **each** direction.
* Both use `wilsonH U = chir * wilsonX U`, `polarity H = (H/16) * ∑' k, signCoeff k * (1-H²/256)^k` and `overlap U = (1+chir*polarity(wilsonH U))/2`. No factor-two overlap or changed Wilson mass is involved.
* The actual regulator takes massless tuning zero and `fixed_massless_literal` identifies its `actualD` with this `overlap U`, without a continuum limit. Its `originalDenominator`, `originalNumerator` and `originalExpectation` use literally the same `gaugeDensity β U`, `linkMeasure n`, and original full ordered Majorana matrix as `NATIVE-FINITE-MASS-INTEGRAL.md` and `NATIVE-CENTERED-COMPLETE-PAIRS.md`.
* `../mass_gap_u02_finite_measure_20261228/ChiralModes.lean` defines the plus and minus modes as intersections of the kernel of `r.actualD U` with the kernels of `1-chir` and `1+chir`. `OverlapIndex.lean` defines `indexValue r U` as their **complex** dimensions' signed difference. It is exactly the plus-minus excess in the occupied coordinate convention, not the number of quaternionic pairs. The latter would halve the excess and is not the index used here.

There is an additional unambiguous seam match: `IndexTransport.Spin.four` proves `kernel U (fun _ => true) = wilsonH U`; its proof first identifies `shiftWith U (fun _ => true) = shift U`, then expands the exact Wilson polynomial. `IndexTransport.Identity.exact_trace` gives `(polarity (kernel U s)).trace = -2*(indexValue r U:ℂ)` for every Boolean seam mask. `LatticeLinks.trace_eight` therefore gives, for the actual all-four-AP field, `Tr polarity(wilsonH U) = -8 k`, with integer `k` and actual complex index `4k`. The seam-independence theorem changes only a flat spin line, never the physical gauge density or source normalization. We use only the all-AP instance.

The following pinned original receipts are independently checked repository artifacts, not a fresh 4.32 replay of their four thousand modules. The original 4.19 `LatticeLinks` run rebuilt 19 modules with `-j1 --trust=0 -DwarningAsError=true`, compared all 81 axiom reports and a second fresh serial build byte-for-byte, ran the empty-kernel checker on 81 roots (51,271 constants), and verified the integer closure up to its original physical support and tower (45,843 constants). `four`, `trace_eight` and `density_invariant` list only `propext`, `Classical.choice`, `Quot.sound`. The independent second run reports `PASS 19 modules with identical sources, objects and reports`. We checked the source signatures and receipt bytes at the pinned tree; we do not claim a separate full independent rerun in this lane.

| Source relative to `n1/research` | Git blob |
| --- | --- |
| `overlap_lattice_links_20270101/LatticeLinks/Support.lean` | `c51fab6a28f146557f9df5c386eab957e70536c2` |
| `overlap_lattice_links_20270101/LatticeLinks/Trace.lean` | `4095b6ca86bf298561974e85179794653f400f18` |
| `overlap_lattice_links_20270101/LatticeLinks/Density.lean` | `0f3d2097975667a2750084d568b5b7767602e52e` |
| `overlap_lattice_links_20270101/RECEIPT.md` | `be2eec04ed6a1d8c40ee2688db8419369b7fe8b8` |
| `overlap_lattice_links_20270101/VERIFIED.txt` | `0c0328aadd9a277aaa9fad71896e379353ae7b47` |
| `overlap_lattice_links_20270101/axioms.json` | `9d249ff8d6a7574092ece6c808ec5714b0f78743` |
| `overlap_index_transport_20270101/IndexTransport/Identity.lean` | `f047b3aad2c51108e129a28a472b0e2fbf0fae3e` |
| `overlap_index_transport_20270101/IndexTransport/Spin.lean` | `e0270e00d9b6d687878a95945dafc2ce5676a8ca` |
| `mass_gap_u02_finite_measure_20261228/ChiralModes.lean` | `911c5735ecfdba53281b932c9383d2034e7004a9` |
| `mass_gap_u02_finite_measure_20261228/OverlapIndex.lean` | `cca5401c957699e572a805a701c7e94302e058e6` |

## 2. Exact all-rank centered charge at the actual source, no zero-vacuum inverse

Let the actual mass-zero D be the literal operator above, Γ the physical grading, C the physical charge form. On the collar D is normal, D+D*=2D*D, and ΓDΓ=D*. Hence ker D and its orthogonal complement reduce Γ. The exact native relations `count_chiral`, `plus_fixed`, `minus_fixed`, `axial_index` described in §1 identify the signed kernel dimension as ν=`indexValue r U`. The real physical C satisfies the transpose compatibility with Γ and with the D singular-height projectors; each kernel chirality has even dimension and is paired in the original order.

On the complement of ker D the centered matrix is

\[
 K_0=(1-D)D^{-1},\qquad K_0^*=-K_0,\qquad \Gamma K_0\Gamma=K_0^*=-K_0.
\]

The first identity follows by multiplying `D+D*=2D*D` on both sides by the complement inverses. Thus each nonzero centered pair has opposite chirality, since C preserves the two chirality blocks. The D=1 sector contributes zero. These inverses are on the finite nonzero complement only; no uniform gap or inverse on the original kernel is used. The kernel's exterior slots must all be saturated by uncontracted exterior sources. This follows directly by splitting the ordered Berezin integral along the C-compatible kernel and complement: the action on the kernel is zero, so its top exterior degree must be supplied by the source. Changing to this paired basis multiplies the complete exterior coefficient by its one fixed determinant; it neither alters the charge nor allows independent signs on principal minors. The centered unit-contact exponential acts only on source variables, not on the kernel integration; every kernel variable is still required. Off the kernel its subtraction is exactly the centered pair above (the original signed left-source convention is retained).

Consequently every nonzero massless centered coefficient of prescribed actual chiral slots has excess Q=ν. This includes repeated positions, different pullbacks and arbitrary complete sums of homogeneous rows, not just diagonal complete pairs. The excess assertion is a statement about the *undivided* coefficient even when the empty coefficient vanishes. There is no claim that a raw, uncentered same-sign contact itself has Q=ν; one must first retain and subtract the original unit contact.

For separate signed mass parameters m+,m− expand the true microscopic exterior mass product over all signed pairs as in `../mass_gap_d01_vanishing_sea_mass_20261229/source.md` §1. A coefficient carrying explicit external Q and mass monomial \(m_+^{p_+}m_-^{p_-}\) is a mass-zero centered coefficient with appended full microscopic pairs, of the same ordered exterior functional. Each appended same-chirality pair contributes ±2, so the only possible nonzero coefficients satisfy

\[
 Q+2p_+-2p_- = \nu\in4\mathbb Z.                                  \tag{1}
\]

The literal order and the sign σ in each mass pair are unchanged. Equation (1) does not infer that the vacuum vanishes at Q=0 unless zero modes truly forbid it; it allows ν=4k, and accidental balanced zero modes are included. On equal mass m this gives the precise finite parity for the unscaled centered coefficient: when Q is even, \(W_Q(-m)=(-1)^{Q/2}W_Q(m)\); for odd Q the coefficient is identically zero. In particular a complete same-chirality odd tag of charge ±2 modulo four is odd in m, and has zero constant coefficient. A tag with several appended groups qualifies only if their complete total Q is ±2 modulo four. This parity is not a statement about the separate \(\sqrt{1-m_\sigma}\) raw field conversion, which must be kept intact.

The stronger exact chiral transformation of the two-parameter unscaled polynomial is `e^{iQα}W(e^{2iα}m+,e^{-2iα}m−)=e^{iνα}W(m+,m−)`; this follows coefficient by coefficient from (1). We retain the anomaly at general α. Only the quarter action is invariant from ν∈4Z; no nonanomalous continuous axial symmetry is asserted.

## 3. The physical corrected history, not the off-cap auxiliary kernel

For each finite regulator selected at a given true fitted β, the original gauge marginal is carried by the collar `gaugeDensity β U ≠ 0`. Indeed outside this set the *actual original integrand* is identically zero, including its full undivided source at any mass. The original physical numerator and denominator contain that very same factor. Corrected PRIMARY §1 and §2 keep this original physical gauge input and all its compulsory factors; MASK introduces clipped extensions of numerical factors only in its exact distributive identity. Those auxiliary off-cap extensions are not the physical overlap operator and cannot receive an index assertion. Apply (1) to the actual microscopic U before its exact selected-history re-expansion, not term-by-term to an off-cap numerical list or to an arbitrary intermediate band projection.

The physical source identity is pointwise on the entire collar, so pulling it back under the actual gauge sample and preserving the original compulsory factors, then summing the complete finite re-expansion, preserves zero coefficients. This does not require positivity of each split term. Even if the selected finite expansion contains nonphysical intermediate numerical terms, it may be used for estimates only after the complete same-source identity has been summed. The same physical vacuum must divide both sides; its finite nonzero denominator was verified analytically in `NATIVE-PFAFFIAN-ORIENTATION.md`. A scalar common mass normalization changes the signed coefficients only by the same full scalar factor in numerator and denominator. It is not an alternate fitted vacuum. At finite fixed cutoff m=0 the charge-two value is exactly zero, before any limiting, exceptional-event or probability argument.

Use this source-level conclusion in `ACTUAL-CRITICAL-MASS-RESPONSE.md` for the compulsory odd charge-two tag and the positive-mass derivative estimate, and in `ACTUAL-CONDITIONED-OBSERVER-RANK.md` for removal of that mass-zero odd-tag term. The index alone supplies no quantitative derivative estimate; those use the actual sharp running, Local/Ball and common selected history established only on the admitted analytic bank. Likewise a fitted general field map may include components of other charges. It must satisfy its own exact charge projection or a proved small exterior mismatch; `LatticeLinks.density_invariant` verifies the original insertion, but the `IndexRoot.TurnData.turn` condition explicitly remains unproved for the chosen ordered field map. Do not claim this corrects the whole operator-map turn defect or constructs the limiting Ward current. No physical mass-gap, uniform infrared bound, MSOS state, or continuum existence is assumed or obtained.
