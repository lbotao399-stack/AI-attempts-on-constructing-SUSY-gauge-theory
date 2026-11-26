# Review of the complete Ward-defect source theorem

26 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Author reviewed: `/root/b08_determinant_signal`.

**Accepted for the stated actual physical source identities.** B08
remains open; accepted Wilson score remains 40. This is an internal AI
review, not external human refereeing or proof-assistant certification.
The reviewer supplied the unfolded readout sign check and requested the
physical-boundary correction during development. Both are present in the
reviewed final proof; this is not represented as a blind review.

## 1. Full polynomial reflection

The original reflection matrix `-C gamma_0` has the required signs for
the temporal and spatial Clifford matrices. Its action on the complete
fermion bilinear gives `(-C gamma_0)^T C* (-C gamma_0)=-C`; reversal of
the two Grassmann factors supplies the other minus sign. This is an
identity of the complete action, without an inverse or a sign assumption
for each fixed-background Pfaffian.

I checked the incoming derivative conversion: row `a` of `Ad U^(-1)`
is column `a` of `Ad U`, so the indicated left-derivative combination
is the right derivative `U T_a`. Temporal link inversion exchanges left
and right derivatives with a minus sign. The endpoint-averaged force is
therefore a vector under reflection.

The original exact divergence identity determines the full reflection
of `R`, rather than replacing it by a leading curvature term. For the
cubic part, the bracket is the endpoint derivative of the entire
fermion action. Its vector sign and the exterior `gamma_mu lambda`
vector sign cancel. The bracket is even, so moving it past the exterior
gluino adds no odd sign. Its internal reversal has already been paid by
the full charge identity. Thus the proof retains the entire point-split
cubic and establishes `Theta B_0=-C gamma_0 B_0`.

## 2. Physical strip identity and its boundary restriction

The four-step placement is necessary because the translated clovers in
the original defect can reach two slices from the center. The canonical
normalizer is `(2 kappa)^(-24 N^3)` for the four-step mark, and each
source gluino has its own `sqrt(2 kappa)` factor. The two linear-current
marks are padded on both sides; the neighboring supercurrent marks give
exactly `(T^2 T_S-T_S T^2)/2` with the displayed sign.

The initial draft's reference to arbitrary boundary Fock vectors needed
correction: the original variation changes temporal links and cannot be
applied to a raw temporally gauge-fixed kernel while holding arbitrary
unphysical boundary data fixed. The final proof performs integration by
parts in the **unfixed compact strip**, retaining all temporal Haar
links, between smooth Gauss-invariant physical boundary wavefunctions.
The center variation acts trivially on their original boundary fields.
Only after that identity is obtained is the strip identified with the
positive physical transfer; restoring temporal gauge has no effect on
the physical boundary wavefunctions.

The resulting bounded identity is asserted on the complete physical
Hilbert space. Density extends the smooth-boundary calculation there.
It is not asserted for arbitrary unphysical vectors, raw gauge-fixed
kernels, conditional coarse fields, or unintegrated source polynomials.
The two separated four-step strips at `5<=t<=N-5` have no Ward contact.
Coincident source products remain outside this substitution.

## 3. Complete positive source form and cancellation

I independently contracted the full spinor indices in the ordered
two-point trace. With the probe replaced by its actual adjoint, the
readout matrices are

\[
-C^T(-C\gamma_0)=\gamma_0,\qquad
-(C\gamma_0)^T(-C\gamma_0)=I.
\]

Thus both unfolded readout signs in (19) are positive. The opposite sign
in the earlier folded coefficient uses the reverse transition and is
consistent. The full positive Gram matrix has rows
`(c2,c1,b2)`, `(c1,c2,b1)`, and
`(conjugate(b2),conjugate(b1),ell2(G^{B0,B0}))`.
The `gamma_0` operation keeps the whole spinor.

The complete physical source identity gives
`B_0=-partial_0^c S_0-m chi` at the integrated operator level. Expanding
its norm gives both mixed terms `2m s2`, while `|b2|^2` contains the
matching `2m c2 s2` term. The explicit mass cancellation in (23) is exact.
Implicit dependence of the physical thermal law on the mass remains.
All two-, four- and six-gluino terms of the original source are present
before their complete physical strip integration.

## 4. Exact replay and scope

I inspected the verifier and ran its read-only replay:

```sh
python3 -I -B verify_full_ward_defect_adjoint.py --check
```

Result: **PASS, 33,557 checks including the certificate comparison**.
The actual differentiated hopping fixture retains all 108 Majorana
coordinates on its nine-site support, all directions, all colors and
all four output spinors, with 455 nonzero cubic monomials per output.
The separate coherent fixture retains all sixteen monomials of its
two-mode source algebra, including nonzero pairing contacts. Its scope
is explicitly finite; it is not a physical strip Ward proof or a
trajectory-uniform estimate.

| Reviewed file | SHA-256 |
|---|---|
| `full_ward_defect_adjoint.md` | `0a70368bc93f471edb4008fb0e7c5e5dc9ca6a91ecf35eff6c0e11fc9f5702e2` |
| `verify_full_ward_defect_adjoint.py` | `1dd8545e92904c588d2d9967801d84ceec4c739da61f6610b7d94c08c7050b22` |
| `full_ward_defect_adjoint_certificate.json` | `de0eb36500b5d46e180cdcecfdb5978667487aeba9ae95ba5667cb62a49b8668` |
| `source_registry.json` | `65c6133add6815d7dcae01804c91abcf93fadcc1ad76d7244b9d7fd5ccb8eab2` |

No uniform strictness, physical determinant margin, relative response,
endpoint signs or trajectory-domain bound is supplied. The result is
the actual complete-source positivity and Ward interface, with the
physical-boundary qualification above. No new score or acceptance
prerequisite is introduced.
