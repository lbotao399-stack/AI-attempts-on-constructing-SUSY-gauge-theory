# Independent internal analytic review of the BV–Ward match

Reviewer: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
Author reviewed: internal agent `bv_match_36`. Date: 29 November 2026.
This is a distinct internal AI review, not human refereeing or a formal proof.

## Frozen evidence reviewed

| File | SHA-256 |
| --- | --- |
| `../bv/matched_finite_bv_stokes.md` | `9df4793e750b8045220ea2134893f50a040ed3ab628f1fda5fd6a6cce09ccef0` |
| `../bv/verify_matched_finite_bv_stokes.py` | `a61d26c093f8767c757b45c732bec9f2ebddf4f569ba31d9c5fd3d29b66fabcf` |
| `../bv/matched_bv_verification.json` | `6a223c8e161938003dd3fc26eab51c0c0e3dbbe0892f572a1ab1426a9e1dfcc1` |

## Independent calculations

1. In the coordinate BV convention, the odd Majorana term in the
   Laplacian and the minus sign in the fermion-antifield Hamiltonian
   combine to give the original odd variation. The odd-source sign
   is fixed by the left source: its variation is minus the source
   times the variation of the odd field. The first ghost/probe
   coefficient is therefore `(Q S_total) chi - Q chi`, in that order.

2. In the repository's left-multiplication link frame, the vector
   fields have the negative Lie-algebra commutator. The positive
   structure-coefficient term in the displayed BV Laplacian gives
   the required negative value on a product of two link antifields.
   Applying the full operator twice to a field coefficient times
   that product cancels the frame commutator. The proof and verifier
   retain this term; they do not assume commuting link derivatives.

3. Expanding the ordered two-source exponential gives minus the
   physical ordered sink/probe product. Expanding the first ghost
   coefficient gives the three terms in equation (15), with signs
   `+,-,+`. Both source contacts are present. The Majorana action
   variation also has the stated point-split cubic sign; moving its
   odd link coefficient to the left is necessary.

4. All four clover leaves retain both the direct and inverse-link
   derivatives. The local antiperiodic parameter at time `N/3`
   changes only links incident on that slice and the Majorana field
   there. At the admissible original periods the probe's endpoint
   slices are disjoint. Applying this support fact after the general
   source identity is valid. The antiperiodic centered difference
   is skew under the full temporal sum. The complete spinor identity
   therefore yields the two original signed scalar Ward equations.

5. The coefficient is an identity on the original Haar–Berezin
   measure and remains polynomial in full Pfaffian minors at kernel
   points. The mass and coupling responses retain the partition
   function derivatives and the explicit coupling derivative of the
   cubic insertion. No conditional Pfaffian sign is promoted to a
   physical endpoint sign.

6. The obstruction in equation (28) is valid for the specified pilot:
   `xi` is external, and the BV Laplacian pairs only the original
   fields with their antifields. At zero antifields the nonzero
   first-ghost Wilson breaking cannot be canceled by terms of higher
   ghost degree or higher antifield degree in that restricted
   completion. An enlarged ghost/antifield sector would require its
   own specified data and a compatible reduction; the proof states
   this qualification.

## Replay and verdict

Executed independently:

```
python3 -I -B bvward_mass_20261129/bv/verify_matched_finite_bv_stokes.py
```

The replay passed the declared **11 scientific method groups and one
source-provenance group**. This replay does not add another set of
scientific groups to the packet total. The finite exterior-algebra
checks and the period-36 support check do not evaluate the original
period-36 gauge integral.

**Verdict:** the finite BV coefficient matches the complete direct
Ward identity under the stated convention. It does not construct a
finite QME solution, determine an integrated signed center, exclude
the original response determinant at a candidate tuned mass, or
prove the prescribed asymptotic mass family. No score increment is
supported by this theorem.

Signed: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
