# Independent review: complete electric primitive at the original outer cut

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/uniform_lower_face`.
Human operator: Li Botao. Date: 2026-12-02 UTC.
The reviewer did not author the submitted proof or its verifier.

**Decision: ACCEPT within the stated outer-cut scope.** The full electric
differential middle, including its variable CAR metric, creator derivative,
and complete cubic connection, satisfies the displayed coercive form.
The result does not identify that outer-cut form with the original marked
two-arc current norm and does not establish a Ward sign or score increase.

## Frozen inputs

The reviewed files in `science-next/november_relative_bridge/output/` are:

| File | SHA-256 |
|---|---|
| `complete_electric_outer_cut_coercivity.md` | `e86e3892efac98380d9a9dd8f7477242e91f82e3cb6cb72864430c09bfe91d1f` |
| `verify_complete_electric_outer_cut_coercivity.py` | `ac8554e293eb0d1b9ad63ad427cb45443912363d2043f67c6a1a92162f4d5e41` |
| `complete_electric_outer_cut_coercivity_checks.json` | `b17911809c4a75a6f3ca1f47aa8ab45e1c083835ba453a4fa39e0cfc225452f3` |
| `complete_electric_outer_cut_coercivity_sources.json` | `f6bcffd778abc4d3d7d598a87e90766d1509cdf018378934582acbfe118ecc12` |

The reviewer freshly fetched the four remote blobs in the source manifest.
Each is byte-identical to the named cache, has the stated byte count, and
matches both its Git blob SHA-1 and SHA-256. In particular, the Gauss proof
is now pinned to published commit
`1c655dd33e706636ba69a33f079fec8a8835dadf`, repository path
`n1/research/november_b08_ward_sign_20261202/gauss_electric_coercivity.md`,
and blob `4c3f85757d7eb0ed023a6681880960b396995328`.
Its published bytes equal the independently accepted supplier.

This revision binds the review to the author's provenance-only refreeze.
The source-anchor paragraph, footnote, and source metadata changed; the
mathematical content and verifier did not. The complete old and new
execution receipts agree after removing their proof-hash field. The
reviewer reran the unchanged verifier against the refrozen proof and
obtained the new receipt exactly. No author file was changed by the
reviewer.

## Mathematical checks

1. **Full original spinor and source order.** The native transfer frame is
   fixed in `all_slab_majorana_transfer.md`, Section 2, at
   `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`, path
   `n1/research/continuum_20261124/all_slab_majorana_transfer.md`, blob
   `e43f6139774cd87ca54f764fa8f9705667c8726c`.
   It has diagonal temporal gamma matrix and
   `gamma_i=[[0,i sigma_i],[-i sigma_i,0]]`.
   Its complete electric four-output coefficients reduce exactly to the
   two Pauli annihilation and two Pauli creation coefficients in the
   submitted proof. The creator remains in its original differentiated
   order. The full norm agrees after the fixed unitary spin change
   `(1/sqrt(2))*[[I,-I],[I,I]]` to the current reader frame.
   This matrix has determinant one and gives the correct congruence of
   the charge-conjugation matrix. This is a basis conversion, with no
   physical source rescaling.

2. **Variable CAR metric.** The complete CAR gives precisely the
   principal metric `2 B_m^(-1)` and the submitted anti-Hermitian,
   antisymmetric-index coefficient. Since `B_m<=13 I/2`, the principal
   lower bound is `4/13` times the full derivative form. This argument
   allows every site and color entry of the inverse matrix; it does not
   diagonalize or truncate the physical field.

3. **Every differentiated coefficient is paid.** The integration by
   parts in equation (12) retains the derivative of the entire
   coefficient. The first and last terms of (16) form the two global
   linear divergences and their adjoints. Their scalar CAR bound is
   extensive in `N^3`. Keeping this global grouping is necessary: a
   separate estimate for every derivative summand would lose the
   stated volume power. The other two terms and the scalar contact
   introduced by reordering have the claimed local coefficient bounds.

4. **Physical Haar bracket.** Only the equal-site, equal-direction Haar
   bracket survives. Its sign before Gauss is minus the transformed
   charge times the electric Gauss generator; on physical sections it
   becomes plus the transformed charge times the original matter
   charge. Positivity of this variable-metric product is not assumed.
   Its absolute form is bounded by `48 N^3`, using the entire original
   onsite Fock space. No derivative is lost by commuting a Gauss
   generator through the metric: the proof never makes that step.

5. **Uniform localization and the full connection sum.** The two-sided
   weighted inverse-square-root derivative bound in (4) follows from
   the stated resolvent integral and the full derivative trace norm.
   The spatial sum `15625` holds also on the periodic lattice. For the
   cubic connection, fermionic support truncation is used only to
   estimate the untruncated operator. Arbitrary gauge dependence of
   its scalar coefficients does not spoil graded anticommutation on
   disjoint fermion supports. The floor in the radius
   `floor((ell-1)/2)` costs at most `13/12` relative to
   `(12/13)^(ell/2)`, as included in the bound. The resulting norm
   squared is at most `2^47 N^3` for all four outputs.

6. **Constants and coherent contact.** The principal form after
   absorption is at least `4/39` times the derivative form minus
   `2^90 N^3` times the norm. Restoring the creator divergence gives
   `2/39` with the same weakened extensive cost. Restoring the exact
   factor two and the complete connection gives `4/39` minus
   `(2^91+2^47)N^3`. The final weakening to `1/13` and `2^96` is valid.
   All these estimates retain the full creator derivative and cubic
   contribution.

7. **Original current columns and domains.** The canonical frame
   unitary is gauge covariant and therefore preserves the physical
   Gauss domain. It commutes with scalar plaquette multiplication, so
   the inherited current-relative plaquette estimate is unchanged.
   The uncertainty inequality can be applied afresh to the transformed
   whole column family at the same cut. Smoothness at each fixed
   regulator and the retained positive smoothing arcs justify the
   form domains and the Hilbert–Schmidt column sums.

## Replay

The author verifier was rerun with isolated Python and passed all **409**
exact assertions. Its complete JSON output is byte-identical to the
declared execution receipt. It retains all **64** onsite Fock states and
every four-spin coefficient.

The separate reviewer implementation
`review_verify_complete_electric_outer_cut.py` uses Kronecker-built
canonical matrices, a different nontrivial rational metric, and the
original native gamma matrices. It passed **91** exact checks: seven
spin-basis and charge-conjugation identities, all **81** complete
original-gamma coefficient identities, and three independent extensive
constant checks. This replay complements the all-volume analytic review;
it is not a sampled gauge-field computation.

## Scope that remains unchanged

Equations (40)–(42) apply the complete electric middle to the already
propagated original column at the stated outer cut. The full electric
mark in a physical correlation has that middle between its original
neighboring transfer factors. The proof explicitly does not equate these
placements. The actual signed spin slopes and the same-reader-weight
Ward residual estimate remain unproved. The present decision grants no
negative-numerator or score claim.

There is no blocking finding within the frozen proof's stated scope.
