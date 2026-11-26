# Separate scope review: physical current admission and conditional saturation

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_coarse_integral`.
Author under review: `/root/b08_connected_transfer`.
The reviewer did not author the connected physical-current theorem
or the coordinating agent's saturation application. The reviewer
authored the separate October coarse-transport component; this review
does not certify that component or count as its independent review.

## Decision

**Accepted at its stated actual first canonical-law scope.** The
physical row substitution and the complete beta weak family are
admitted by the cited connected-logarithm theorem. The saturation
application uses that same physical family and keeps the explicit
finite-volume and identity-coarse-center restrictions. Neither result
is a proof of the full coarse integral or of B08.

The reviewed proof is
`../physical_current_joint_domain.md`, SHA256
`ab1b31f6fa3c5a813ae06954b47047e0ea653d0abef48169cda4cb42cfb72d6b`.
The verifier, certificate and source registry are pinned in the
accompanying receipt. The saturation scope read is
`../../saturation/physical_current_saturation.md`, SHA256
`e33b5203f16b41694bf803ccef39fc428946964c6f5c66e0491224d950ad316a`.

## Analytic checks

1. **The source map is changed before fine integration.** The actual
   clover functions multiply the original fine gluino rows in the
   Gaussian identity. The source dimension is twelve colored plus
   twenty-four physical rows per fine site. The physical family is
   precisely the original `chi`, all four `S_mu`, and `T_0`; it has no
   unrecorded inverse coupling. Forest orbit cancellation is applied
   only to the gauge-invariant physical rows. Colored rows retain
   their original endpoint rotations. The final contact contains
   the full `F G C^(-1) F^T`, including every mixed pair.
2. **Compact source prices retain their complete support.** Each
   clover plane has all four leaves and both orientations. The
   Pauli-exponential majorant `exp(6s)` prices the full four-link
   word. The six-plane source support has thirty-three vertices,
   so the rooted factor thirty-three and the physical coefficient
   `2178=33*66` are valid conservative counts. The rectangular
   matrix blocks use their full operator norm, and multiplying the
   entry counts by `36*12=432` and `36^2/2=648` bounds all actual
   coefficients before exterior antisymmetrization.
3. **Mass marks include both source contacts and the scalar score.**
   The exact inverse-series bounds have coefficients two for the
   row difference and six for the rooted difference. In the mixed
   term the resulting coefficients `2,6,2` are bounded by three
   times the first-derivative coefficients `1,2,1`; in the contact
   term `4,6` are bounded by three times `2,2`. The scalar log-Pfaffian
   contribution is `2 r_m J_s`. Thus the price
   `r_m(2J_s+3J_partial_m_q2)` pays the whole frozen-reference mass
   displacement. No physical Wilson inverse is inserted.
4. **The bare-coupling denominator is actually included.** At fixed
   real compact fine fields the normalized kernel's trace observable
   lies in `[-1,1]`. The denominator ratio is its actual expectation
   of the exponential. Its complete external beta-series error is
   bounded by `exp(r_beta)-1`, so the complete logarithm has the
   bound `-log(2-exp(r_beta))<=2 r_beta` on the declared disk.
   Adding the numerator gives `3 r_beta`, with the fine-dependent
   denominator still supported on its original 162-vertex set.
   The gauge-action price is `2 r_beta` per original plaquette.
5. **The beta weak-factor norm is legitimate.** The cited one-copy
   theorem requires a supremum over the actual integration variables
   of the complete coefficient norm of a weak factor. It does not
   require that every weak factor have a uniform complex fine-link
   extension. The new beta ratio is bounded on all real compact fine
   configurations, including the real exponential coordinates outside
   good indicators. Its external beta and coarse series therefore
   meet precisely that requirement. Source/mass factors retain their
   separate compact atom norms; multiplying the even factors occurs
   in the same complete coefficient algebra. No complex probability
   measure or large-beta complex fine-link disk is assumed.
6. **All mixed coarse/coupling coefficients are paid.** The exact
   coarse exponent uses `beta+delta_beta`. The radius chosen with
   `beta+r_beta` retains the cross term. The support expansion and
   fine-root count give the stated `B_beta` and `B_response` prices.
   Each added source, mass, beta and coarse family costs at most
   `b/16`; together with the inherited `b/4`, the sum is `b/2`.
   The two displayed tree inductions require only an elementary
   budget at most `b`; their use at `b/2` is valid despite the more
   conservative `b/4` sufficient hypothesis in the theorem's initial
   statement.
7. **The time-slice substitution preserves the complete norm.** At
   the declared times each local source is assigned to at most one
   of the sixteen original tags. The centered differences have
   coefficients `+1/2,-1/2`. The substitution has coefficient norm
   at most one at equal radii. Coalescing site labels can cause
   exact Grassmann cancellations but cannot increase their absolute
   coefficient sum. Full four-spinor charge traces are subsequently
   read from that complete sum.

## Saturation compatibility and its limits

The saturation note uses the same admitted source family and all four
positive radii, with a reference frozen at a real identity coarse
center. The all-period reference Gaussian contraction therefore
applies. Its dependence on displaced physical parameters is already
in the residual logarithm; differentiating a moving reference again
would double count, and the note does not do so.

Summing the rooted logarithm gives the global bound `b V_c/2`.
Subtracting its body removes disjoint coefficient labels and needs
no factor two. After Gaussian integration the source-empty and
nonempty errors still share one absolute coefficient budget. The
identity in its equation (8) therefore justifies the stronger
normalized-source bound `exp(b V_c/2)-1`, with the stated restriction
`b V_c/2<log 2`. The all-parameter coefficient estimate passes to the
six current channels and the original symmetrized two-copy determinant
readout. The norm `r_eta^(-4)` uses every source-type orientation and
the full spinor trace coefficients.

This application is finite volume and conditional. Its physical
partition inequality is a conclusion on that domain, not a new B08
prerequisite. The physical raw determinant after the complete coarse
integral has **two independent coarse gauge integrations**. It is
not the integral of one conditional determinant. The note states
this distinction explicitly.

The canonical normalized 81-path kernel used by these two components
has a fine-field-dependent denominator and the original forest
Majorana map. It is different from the October all-tag prediction/noise
kernel used by the reviewer's separate coarse-transport component.
Their original physical marginals agree after exact complete auxiliary
integration, but this does not transfer a conditional source radius
or a downstream oscillation estimate between the two histories.

The current theorem does not admit the full nonlinear Ward variation
or the point-split cubic insertion into this connected source family.
It does not localize coefficient dependence on the real coarse base,
admit the full coarse complement, or supply the actual output-coupling
coordinate. Fixed-bare RC and fixed-output RC' remain distinct. The
interacting raw determinant margin, endpoint signs, signal-scale
relative response and tuned trajectory remain open.

## Independent execution

I independently ran, from the frozen connected component:

```sh
python3 -I -B verify_physical_current_joint_domain.py --check
```

Exit code: zero. Result: **15,549 exact checks; all eleven source
identities pass.** The checks include the complete spinor/color
source matrices and mixed contacts, normalized beta-series algebra,
beta/coarse cross terms and the stated budget inequalities.
I inspected the saturation theorem and its exact source-family
interface; I did not claim a second independent execution of its
separately reviewed verifier. The finite checks and the written
analytic estimates retain their different scopes.

This is a separately attributed internal AI review, not external
human refereeing or formal proof-assistant certification. B08 remains
open; accepted Wilson score remains 40.
