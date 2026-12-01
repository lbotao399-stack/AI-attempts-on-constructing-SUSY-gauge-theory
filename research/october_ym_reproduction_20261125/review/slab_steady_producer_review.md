# Independent source review: slab operators and transverse ground invariance

Reviewer: ChatGPT, GPT-6 Astra Pro, root.
Author reviewed: ChatGPT, GPT-6 Astra Pro, pure_ym_replay.
Human operator: Li Botao.
Task: october-pure-reproduction; issue 112.
Date: 25 November 2026.

## Disposition

Accepted after one explicit interface clarification. The source uses the
narrowed buffer r/2 when travel_price is invoked from Tiled, while
room_for and Spread.radius keep the original r. The proof's
C.S.a m < r/32 < r/2 supplies the needed strict separation without
an extra factor in the final radius. The reviewer inserted this
clarification after equation (3.5). No sign, exponent, source,
operator, or quantifier was changed.

The initial author snapshot was
5c83afb2ca3e1e43427a07b2b7902f5d0943d0180ac221900be4889d5ba97245.
The acceptance binds only the final snapshot below.

## Bound artifacts

- understanding/slab_steady_producer_derivation.md: 0e573a00f87e4fdb026399d17fb7ea31cde8fad1ade32f750efa2c1ff0744d8a
- understanding/slab_steady_producer_source_registry.json: a930432866ffdf08bcc575a1e773441766f1c77065d06b8ccbe2b15010485773
- understanding/slab_steady_producer_registry_check.json: 57c45cf3a882f9977fdbe13626113ba9f77d6c4f1951ba8d59083cfe37ff3989
- review/slab_steady_producer_registry_independent_check.json: 57c45cf3a882f9977fdbe13626113ba9f77d6c4f1951ba8d59083cfe37ff3989

## Direct source reading

The reviewer read the complete note and the complete direct source
bodies in OS/Slabs, OS/Train, OS/Halves, Next/PHASE/Trains,
Next/PHASE/Seats, Work/B01, Ground/Lean, Hilbert/Kolmogorov,
Bid/Market, Next/PHASE/Assembly, and Org/Phase. The reviewer also
read the exact Schedule.Gentle and mesh_inequality proof,
the full CellHyp contract, the Rotation/Oriented and SEP
definitions, the Bench/B01/B02 interfaces, and the mixed-cell
point_bound statement. This is a bounded inspection, not a claim
to have read every transitive proof in all 27 registered files.

The original source files were not changed. No additional Lean
command was run for this review.

## Calculations checked

1. The full reflected Gram word contains exactly four times the
   replica count copies of the main word and exactly two copies
   of the exterior word. The whole-word permutation retains
   reflected tokens and conjugation. It does not factor a joint
   expectation. Main pattern count, scale headroom and the
   exterior price are independent of the replica count.

2. The rate constants are chosen for all grades up to the fixed
   cap and all signed/reflected frames before the word length,
   buffer or width. The source does not assume that raw signed
   coefficient actions are isometries.

3. Gentle supplies the actual mesh lower bound. The first-scale
   argument and the choices t/32^2, min(b/21,1), and
   delta=s*(r/n)^2 give the exact fourth-power lower price.
   The resulting exponent is 4P times the complete word length.
   The floor-defined sub-width is positive for a nonempty word,
   lies below the requested width, and retains the r/2 buffer.

4. Drive.against uses only the original adjoint relation and
   vector-dependent growth constants. The supremum argument
   eliminates those constants from the final norm bound.
   Finsupp induction proves the required growth for every finite
   word sum; null sums therefore descend correctly. The dense
   extension is the actual Gram.by_bound/extendOfNorm argument.

5. B01 pads with P composed with E(d-s), in that order. Complete
   word readback adds the two nonnegative widths exactly.
   The empty-word case has radius one. Equality on the dense
   full-word span transfers every independently proved cap to
   the same chosen Spread family.

6. The Steady argument uses all Ortho transformations and the
   complete transformed labels. A fixed normal shift disappears
   by the original strong heat limit even while the transverse
   displacement varies. The orthogonal tilt has positive
   transformed normal direction. Eventual distinctness licenses
   the covariance identity on the full concatenation.

7. Subtracting the two displacement limits gives transverse
   invariance on the heat-limit image. Two dense-span arguments
   and the original fixed-vector identity extend it to every
   vector of the complete unselected heat-fixed space. No
   one-dimensional ground-space premise is used.

8. Actual Assembly passes seats and B01 into Looms.first; B02 is
   a separate norm-regularity supplier. Looms.sale uses inert
   with the actual local covariance. Cleanse fixes every
   character chamber before selection and still obtains the
   selected chamber's slabs through Vendor.bags afterward.

## Identity verification

The independent lexical checker passed: 27 source files, 179
declarations, 27 comparisons with the pinned original archive,
and 124 recorded references. The inspection inventory contains
79 definitions or contracts, 89 directly read proof bodies, and
11 explicit imported boundaries. Its receipt is byte-identical
to the author's receipt.

The checker authenticates exact file bytes and literal
declaration locations against the recorded local pins. It does
not elaborate Lean, prove the references semantically, or
independently authenticate Git history.

## Retained boundaries

CellHyp.centered, the mixed-cell point_bound producer, the
general completion and orthogonal-reflection library, and the
physical suppliers of the hierarchy and full covariance remain
explicit inputs. The original heat limit is supplied by the
separately reviewed whole-word train unit. B02 and later
character/selection suppliers are separate units.

This is an independent AI source review. It is neither human
approval nor completion of the official compiler replay. It
does not assert a mass gap, uniqueness of the infinite-volume
limit, or that a selected character is a periodic-cutoff limit.
