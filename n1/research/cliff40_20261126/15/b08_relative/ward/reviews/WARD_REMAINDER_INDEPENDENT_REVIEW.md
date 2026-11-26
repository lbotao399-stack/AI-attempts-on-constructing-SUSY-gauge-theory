# Separate mathematical review of the complete Ward remainder

26 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/b08_direct_ward`. Author reviewed: `/root/b08_new_scope`.
This is an AI review by a separate agent, not a human review or a
formal proof-assistant certificate. The reviewer coauthored the earlier
complete-saturation input; that dependence is explicit. The present
review independently checks this note's local Ward calculation, source
bookkeeping, analytic use of the pinned inputs, and exact replay.

**Disposition: accepted within the stated conditional, absolute scope.**
No mathematical correction remains in the frozen version. This does
not certify B08, a physical current determinant margin, a mass-slope
margin, or a change in the accepted Wilson count.

## Exact objects reviewed

| File | SHA256 |
|---|---|
| `complete_ward_remainder.md` | `b6dd0e3d70843b3cb157ee5e05c9ba950f3a9010b6b3e132318f00e5829220a9` |
| `verify_complete_ward_remainder.py` | `52e46bdeadce2eb2a9441af42b948607029a4aabba1ea26ab6162119c9538789` |
| `source_registry.json` | `45acad8ea6892191a2e5dfa3ffaf763aacd705938610c14d6b23ead1efa9648a` |
| `complete_ward_remainder_certificate.json` | `d34e5ec3925fbe80f0d063fb010afa3d68b41bbdb5d559b1fafdc75dcb352936` |

The proof, verifier, registry, certificate and all ten source blobs were
copied without alteration into a separate local replay directory.
`python verify_complete_ward_remainder.py --check` exited successfully
and reproduced **4,253 exact checks**, including the ten Git-blob checks.
The separate machine-readable receipt records the same hashes.
The copied replay tree is verification material and need not be published.

## Mathematical checks

1. **The complete original defect and force.** The four linear-in-gluino
   terms and the original point-split cubic are retained. The fundamental
   path convention, positive coordinate sign in the link exponential,
   incoming endpoint conjugation and original thermal seam signs agree
   with the pinned canonical current dictionary. Rooting a positive
   plaquette occurrence at `U_e B A` and a negative occurrence at
   `B A U_e^{-1}` gives the factor one half in the force formula.
   The exact word counts are 576, 1536, 192, 192 and 96; their absolute
   coefficient budgets are 48, 96, 12, 12 and 24. Their sum is 192,
   their maximum length is six, and the complete cover support has
   256 positive-link representatives and 121 vertices.

2. **First derivative and remainder.** The derivative of the full clover
   gives the displayed centered stencil with its minus sign. Its four
   Bianchi combinations vanish coefficient by coefficient because the
   original periodic shifts commute. This proves the zero first
   derivative while keeping the entire nonlinear Bianchi expression.
   The first force derivative agrees with the rooted plaquette formula.
   The complete first derivative of the Wilson, product, force and
   Bianchi terms stays inside the same interacting expectation.

3. **Norm and moment constants.** Twice the fundamental operator norm
   bounds the full quaternion color-vector norm. Combining that factor
   with the Taylor integral one half and the second word derivative
   one quarter gives the coefficient one quarter in the complete row
   estimate. Thus

   \[
   192\,6^2/4=1728,\qquad 1728\cdot24=41472,
   \qquad 12\,6^2/4=108,\qquad108\cdot24=2592.
   \]

   The moments
   \(\mathbb E|z|^2\le\log B/t_0\) and
   \(\mathbb E|z|^4\le2B/t_0^2\) imply the stated third-moment
   bound by Cauchy--Schwarz. Generalized Holder handles products
   of different links without an independence assumption. The resulting
   first remainder is of order exactly bounded by the displayed
   constant times \(g^3\), relative to the positive lifted body.

4. **Full point-split cubic.** Both twelve-coordinate endpoints of the
   differentiated Wilson matrix are present. Its two full off-diagonal
   blocks have total rank eight and norm one. Charge multiplication
   gives a skew matrix on the same full endpoint space. Its exact
   skew congruence factorization has four pairs, so the quadratic
   insertion has complete two-row price eight. Both incoming and
   outgoing terms then have total price

   \[
   \frac14\cdot4\cdot3\cdot(8+8)=48,
   \qquad48\cdot24=1152.
   \]

   This calculation retains the original point-split cubic and every
   coincident exterior product; it makes no replacement of the
   physical field space.

5. **Spinor readouts and all source degrees.** The row estimates hold
   for every unit output spinor row, so the full unitary charge matrix
   or charge-times-gamma matrix can be absorbed before taking the four
   diagonal terms of the trace. The stated factor four is therefore
   justified. The all-degree source estimates use the full number of
   rows in the saturation bound, including the extra two rows in the
   cubic term. The exponents of the existing strict factor are
   \(\max(6V_c-k-1,0)\) and \(\max(6V_c-k-2,0)\).
   The two factorial moment bounds and the source-exponential factorials
   preserve all source degrees. Replacing the maximum by a negative
   exponent in the numerical majorant only enlarges that majorant.
   The coefficientwise mixed colored/physical-source statement covers
   every parity that can contribute after full saturation.

6. **Mass and coupling marks.** At fixed original canonical variables
   the complete insertion is mass independent. Its raw mass derivatives
   therefore have the stated full insertion price
   \(j!\binom{6V_0}{j}2592^j\); the fixed base value of the lifted
   denominator is explicitly distinguished from differentiation of a
   normalized ratio. The original cubic has
   \(\partial_\beta(g^2/4)=-1/\beta^2\).
   Differentiation at fixed rescaled coordinates is correctly excluded
   as a substitute for the physical coupling derivative.

7. **Conditional versus physical Ward identity.** The complete
   normalized-kernel variation remains in the conditional identity.
   It vanishes only after integration over every coarse gauge field
   using the original kernel normalization. An estimate at the identity
   coarse center cannot replace that integral. Common physical
   partition factors cancel in the Ward mass ratio, but the raw current
   determinant and its relative response still require control.

## Replay coverage and limits

The verifier constructs the ordered word expression separately from
the transported matrix-row formula. It compares 4,032 full spinor/color
entries on nonflat rational link fixtures with four thermal-seam
assignments. It checks the force derivative independently, the complete
Bianchi and force stencils, 24 full two-endpoint rank fixtures, exact
constants, source pins and certificate identity.

Those finite fixtures check algebra and bookkeeping. The general
Taylor inequality, Holder estimates, actual-law exponential moments
and complete saturation theorem remain analytic inputs as declared
in the proof. In particular the replay does not prove a relative
current estimate, a connected marked-source expansion, full coarse
integration, cutoff-uniform separated-current decay, or a root history.
The note preserves those limitations explicitly.
