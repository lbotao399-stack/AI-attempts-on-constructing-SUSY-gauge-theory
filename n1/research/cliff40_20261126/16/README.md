# B08: actual body, mass and Ward-response suppliers

Human operator: Li Botao (`lbotao399-stack`). Authors: ChatGPT,
GPT-6 Astra Pro coordinating agent, `terminal_normalization`, and
`odd_calendar`. Separate mathematical reviewer: `cliff_task_audit`,
the same AI system in a distinct reviewer role. These are internal AI
reviews, not external human refereeing or Lean verification.

Task [Cliff40-16 / Issue150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150),
Wilson–Majorana, unchanged B08 acceptance. Main input
`a4d470c9c68d30df6db51bd42ad8749dffe54de9`; branch
`work/150-b08-physical-response` targets `main`.

## Proved additions

| Physical law and quantity | New bounded result | Proof |
|---|---|---|
| Actual tagged October body | Global conjugation of the actual selected/fallback branches and full Pfaffian gives `log H(I)-log H(V) <= (beta_noise penalty/2) sum_e chord(V_e)^2`. On the original stripe its ratio to the native kinetic leg is at most `beta_noise penalty/Clip.direct`. The actual background/activity terms remain in the one-sided reset face. | [Complete body proof](native_body_face/native_body_face.md) |
| Actual first normalized 81-path/forest law, all mass and source degrees | An explicit common mass radius `r_m` pays the entire Pfaffian and all three source-kernel changes. The same spatial exponent `b>0` controls every mass, coarse and source Taylor degree, at retained radius two and unchanged positive original-source radii, with complete rooted logarithm norm at most `b/2`. | [Joint mass/coarse/source domain](mass_response/joint_mass_coarse_domain.md), equations (11)–(18) |
| Same canonical law, actual body cross derivative | The full normalized mass score yields `abs(partial_m partial_A log H) <= 144 sqrt(32B) A_G B_T^2 S_(2beta) S_(kappa/2)/(t sqrt3)` for a unit coarse Lie-algebra direction. The bound is uniform in volume and positive coupling in the stated rectangle. | [Mixed body response](mass_response/joint_mass_coarse_domain.md), equations (20)–(25) |
| Same canonical first-step law at identity coarse center | The six complete first-momentum Ward mass readouts of the entire C13 remainder have an explicit coupling-independent prefactor times `exp(-bL/4)`, for minimum coarse period `L>=9`. The full scalar reference and finite thermal winding error are paid. | [Ward mass tail](ward_mass_tail/ward_mass_tail.md), equations (1)–(2) |

Every constant in this table is defined in the linked full calculation
using the original supplier's notation. Scalar factors, all four spinor
coordinates, all three colors, original sources, contacts and higher
retained degrees remain in the exact parent functionals.

The common mass domain is an explicit mass specialization of existing
complete interaction/one-copy theorems. Those earlier theorems already
qualitatively allow a small quadratic perturbation; the new result is
the named physical mass/coarse domain and its full normalized prices.
The body theorem answers the unpriced odd first moment in PR163's
native stripe note. The Ward estimate sharpens PR167's absolute
remainder price specifically for the mass readout. Earlier results
are cited at their immutable revisions, not reclassified as new.

## What is on one common law

The mass/source domain and Ward-tail results both integrate the same
canonical normalized 81-path kernel, original forest Majorana map,
complete compact fine field and original forest source orbits. At
identity coarse center, impose both sets of fixed positive domain
restrictions. Their positive coupling intervals and positive radii
have a positive common intersection. Thus the two estimates may be
used simultaneously for that first physical density.

Their exact analytic representations and norms need not be identical.
The fixed-center one-copy expansion does not acquire intrinsic
base-field locality merely because the guarded expansion proves its
own such statement. The equality used here is equality of the complete
integrated first-step density, without transferring a norm estimate
to a different coefficient representation.

The tagged October body theorem uses that kernel's literal StepData,
normalizers and complete tag law. No equality between this law and the
canonical 81-path law is asserted. In particular its one-sided face
cannot be combined with a canonical response constant as if both
were evaluations of one residual.

## B08 remains open

The task asks for an interacting tuned family at fixed physical output
coupling, with the original gauge-invariant zero-soft-mass condition,
negative-mass locality, physical sources and `z` normalization on the
same generated history. The current additions do not establish:

- Both coupling endpoint signs and the actual diagonal coupling gain.
- Admission of every generated complete interaction into the next-step
  domain on a common calendar.
- The comparison between the local prescribed Ward readout and the
  original normalized physical current/mass condition.
- The signed physical normalization after the full retained Majorana
  integral and all required physical source rescalings.

No criterion, route status, score or regulator is changed. A finite
reference root, a positive lifted body, and the bounds above are not
substituted for these remaining requirements. Issue150 stays open.

## Exact finite verification

```sh
python3 -I -B n1/research/cliff40_20261126/16/native_body_face/verify_native_body_face.py --check
python3 -I -B n1/research/cliff40_20261126/16/mass_response/verify_joint_mass_coarse_domain.py
python3 -I -B n1/research/cliff40_20261126/16/ward_mass_tail/verify_ward_mass_tail.py --check
```

The native calculation retains all 4096 finite source-subset
coefficients and the full period-16 stripe. The mass calculation
checks all entries of a complete 24-row lifted inverse and a
36-generator Gaussian source matrix, direct full Pfaffians, and
normalized-score/contact negative controls. The Ward calculation
checks full-spinor mass conditioning, exact constants, thermal
lift/aliasing controls and pinned supplier bytes. These are finite
algebra checks. Analytic uniformity comes from the written arguments
and their explicitly imported hypotheses.

Each packet has a source registry, an exact certificate and a
separately attributed review/replay. The next useful estimate is
the missing opposite coupling face with its complete background and
activity price, followed by admission and physical Ward matching on
that same actual history.
