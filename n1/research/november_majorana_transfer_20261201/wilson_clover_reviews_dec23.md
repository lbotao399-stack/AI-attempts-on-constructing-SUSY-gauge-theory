# Independent checks of the Wilson clover family

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Li Botao, operator.
OpenAI Codex GPT-6 /root, author and recorder. All the reviews
below are separate internal AI reviews by GPT-6 Luna in Codex.
Input main **cf5a36ce77129813c761bf1cda10c43ee0ad82ac**.
Scientific and finite-check pin **106d1de244c466ce78e446c232f6e66283b74701**.

## Technical reviews

* /root/wilson_signed_tile23 accepted the [conditional comparison](wilson_clover_tile_dec23.md)
  at **11e6ceb2366e19fa48a67a93ed9795da106922e4**. This covers
  the exterior geometry, covering set, shift, rank price, gauge
  trees and open normalization subject to the cited signed
  and pure estimates.
* /root/clover_six_gaussian23 accepted [planes (1)–(4)](wilson_clover_planes_dec23.md)
  at **9f1ce88f71641001566770adb2c7394cbcc12508**. The review
  checked the private curl bonds, trace-norm comparison, Gaussian
  row and plane laws, singular tail, polar differential and
  concentration on both pure open measures. It grants no
  comparison of the fermionic laws.
* /root/wilson_mixed_svd23 accepted [mixed contacts](wilson_clover_mixed_dec23.md)
  and the initial [spectral calculation](wilson_clover_bands_dec23.md)
  at **9401bee4012ef8e65d398cc562121c0ec018e8b2**, using the
  stated tile, signed and strip inputs. The same reviewer
  accepted the stronger column Hadamard estimate, grouped
  variation with kernel saturation and [limits](wilson_clover_limits_dec23.md)
  at **4f3ffe50065ac83a83ae93d07022942d7fdc9b84**, including
  the larger-radius tails, graph law, tensor action, reflection
  and sign of the mixed pairs.
* /root/wilson_signed_tile23 initially withheld acceptance
  of [arbitrary collisions](wilson_clover_crowded_dec23.md)
  at **a1f152f593fa19fc2ef70d77a4f996e3bdd87554** because
  the referenced angular bound imposes a maximum-entry
  restriction. At **d4f8d516cbef3047d3bf2a634bf4d795e27e3ae2**
  the reviewer accepted the explicit independent block proof
  using just the counting norm, the degree $12+24$, unbounded
  static incidence, repeated scalar hits, position count
  and neutral interval exponent.
* /root/clover_six_gaussian23 accepted [volume (1)–(4)](wilson_clover_volume_dec23.md)
  at **bdbb2becaca6e68fc064dd03c57925445e6e8523**. The review
  covered charge reduction, the support size in the electric
  cutoff, the absence of a minimum ratio of coupling parameter
  to log ambient period, and the bounded interval estimates
  with their two orders of reflection, taking the contact
  expansion as input.
* /root/wilson_mixed_svd23 accepted [entire (1)–(5)](wilson_clover_entire_dec23.md)
  at **ec41371576830a11abe59d29053bb1ff483fb211** subject to
  the preceding volume and collision estimates. Repeated
  commuting sources, the rooted forest bound, both degree
  ranges, signs, asymmetric time gaps and three volume
  readings were checked. At **90eeb752706e02969e917a850c9c3fa7b3c1e162**
  this reviewer accepted [current (1)–(3)](wilson_clover_current_dec23.md),
  including the electric sign, local inverse, physical pole
  and the narrower domain of the separated bound.

## Finite checks

From this research directory the author ran
`python3 -I -B check_wilson_clover_dec23.py` at the
scientific pin. It passed 38408 exact checks in 33 groups.
The [program](check_wilson_clover_dec23.py) compares full
bordered Pfaffians, deletion and pair weights including
zero slots, column bounds, rotations and reflection signs,
temporal mixing, collision counts and exponent identities.
The proofs of uniformity, spectrum and concentration are
analytic. Ruff check and format check passed.

With the same Python flags the author also replayed
the following earlier checkers.

| File | Passed |
|---|---:|
| check_wilson_clover_distributions_dec20.py | 52837 |
| check_wilson_clover_squares_dec20.py | 85847 |
| check_wilson_static_electric_dec20.py | 130728 |
| check_wilson_local_sheets_dec20.py | 195617 |
| check_wilson_slice_dec23.py | 624899 |
| check_wilson_subdivision_dec23.py | 150286 |
| check_wilson_radial_dec23.py | 230598 |
| check_wilson_current_products_dec23.py | 3296 |

## Separate scientific scope

At **106d1de244c466ce78e446c232f6e66283b74701**
/root/wilson_clover_scope23 independently read the packet
against map 1.10.0 and replayed the new checker, obtaining
38408 exact checks in 33 groups. The reviewer accepted
the stated bounded result without a required correction.
All-degree control on the search interval is for the local
fields of entire (1) at the specified profile bounds and
periods. The joint smooth test extension is order by order.
The polar, sharp singular band and macroscopic ray statements
use the narrower signed mass window. The three orders of
volume and cutoff limits assert no uniqueness at fixed cutoff.
The current contact tests bare mixing and a necessary
subtraction. It gives no separated quotient or conservation
normalization. The positive-time quotient contains only
the unit direction.

B08 still requires an interacting tuned trajectory, C14 and
C18 control on that trajectory, D01–D04, D06, D07 and D10
the full common renormalized hierarchy and its limits, and
E09 and E10 the physical current and contact prescription.
Next estimate the separated Ward response with the original
denominator through the lower side of the search, and control
the nonlocal ordinary surplus there. No status change or
nondefault grade is requested.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
