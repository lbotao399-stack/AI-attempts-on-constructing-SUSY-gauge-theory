# Independent AI review of the original physical Ward-source packet

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_direct_ward`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/b08_new_scope`.
This is a separate AI review, not external human refereeing or a Lean
certification. The reviewer coauthored the separately cited saturation
input; that input has its own separate review by the source-packet author.

## Frozen objects and replay

The exact reviewed SHA256 values are:

| File | SHA256 |
|---|---|
| `physical_ward_sources.md` | `af023e7530e0bc420d33db95cca88ea7e38beed3c1fc7ff7daf79db6a8071d65` |
| `verify_physical_ward_sources.py` | `340dd009f95e1da0c5a873b703738e67f6a4478f98f258afc595e23cac4e520d` |
| `physical_ward_sources_certificate.json` | `8389c7d422381f85fa77859d38c02a384fa86156b216c239e851e7ac3dbf59c2` |
| `source_registry.json` | `790a0da18ab51cb36578c326dd0af44f9b93f3f7890f0c18403f4d0c283759a8` |

I copied these exact files and their six source mirrors into a separate
review directory and ran:

`python -I -B verify_physical_ward_sources.py --check`

**Result: all exact finite checks passed.** The output reported 1008
complete link/color clover derivatives, 1008 transformed derivatives,
288 full current-covariance entries, 864 moving-frame coefficients,
16 symbolic bosonic spinor entries, 258 source-factorial inequalities,
224 complete mass-pair coefficients, and the nonflat negative control.
I inspected the verifier independently. Its use of exact rational
quaternions and exact complex Clifford matrices matches the advertised
finite scope. It does not infer the actual Ruelle estimate from sampling.

## Mathematical review

1. **Original sources and the moving forest frame.** The current
   contractions cancel the full adjoint rotations before either
   Berezin integral. Differentiating the exact contraction retains
   both moving-frame terms, which cancel by
   \((Q_\xi R)^TR+R^T(Q_\xi R)=0\). The root, every intermediate
   clover endpoint, and the independent colored-source Haar factor
   remain. This proves the claimed physical-source cancellation,
   not the removal of colored source coefficients.

2. **Actual compact law and curvature powers.** At identity coarse
   center, conjugation invariance and the cited unique stationary
   point force the stationary coordinate to zero. The actual
   coordinate is \(e^{iu\cdot\sigma/2}\), which gives the factor
   \(1/2\) in the link estimate. Every clover plane has sixteen
   edge occurrences with total weight four. Consequently the
   physical row weights 24 and 12 and the moments
   \(k!B/t_0^k\), \(\log B/t_0\), and the stated arbitrary-degree
   extension follow from the original full compact exponential
   moment without any independence assumption. The support counts
   56/33 and 32/21 were also replayed exactly.

3. **Complete Ward-source marks.** The coefficient count for the
   two-fermion part includes all three color positions, both link
   endpoints, four spinor positions and all commuting parameter
   coefficients. It gives the stated
   \(2304\sqrt3(1+\sqrt3)\) and its electric half. The Clifford
   identity leaves both scalar and \(\gamma_5\) terms. The exact
   inequality \(|2\sum_a(F_{01}^aF_{23}^a-F_{02}^aF_{13}^a+
   F_{03}^aF_{12}^a)|\le\sum_{a,\mu<\nu}(F_{\mu\nu}^a)^2\)
   gives the bosonic constants 1152, 1536 and 768 after applying
   the actual curvature moments. No Wilson-action or kernel Ward
   variation is declared controlled by these source-only estimates.

4. **Complete saturation and normalization.** The source note applies
   the separately proved full-matrix bound with
   \(M=2592\), \(q=544239649/544242241\) and exponent
   \(\max(6V_c-k,0)\). Its source factorials, sixteen-tag total
   \(240V_s+96\), both original trace contractions and six
   timeslice numerator bounds are consistent. The factor
   \(3^{-6V_c}\) cancels only upon full retained integration.
   Every displayed source bound is relative to \(H_{\rm lift}\),
   not to the unsaturated body or to the physical partition.

5. **Mass and coarse marks.** A mass mark inserts one of all six
   charge pairs per fine site. The full derivative factor is
   \(j!\binom{6V}{j}\), and its extra source-pair price and
   \(q\) exponent are correct. The coarse ratio acts in the
   original variables; its complete bound is
   \(\exp(4V_c\tau)\). The PR173 stationary coordinate, whitening
   and external scalar factors are frozen, so the scalar
   logarithm of the exact moving lifted-normalizer ratio is
   entirely in the same \(\Xi\) series. Its reciprocal costs
   \(\exp(bV_c/2)\), without an omitted moving reference term.
   Equation (31) records all of these volume factors explicitly.
   It does not assert a new volume-uniform marked connected norm.

6. **Remaining physical determinant obligation.** The common
   physical partition cancels from the original Ward ratio.
   The actual signed raw current determinant still needs its
   own lower bound. The displayed estimates also do not integrate
   the nonadmitted coarse complement, prove the coupled slope at
   fixed output coupling, or establish a repeated-scale history.
   The nonflat clover example correctly proves that the original
   bosonic Ward mark cannot have a compact-supremum \(g^2\) bound.

## Corrections made during this review and attribution

The author incorporated the following requests before freezing:
the original fine-coordinate sign, the explicit scalar Clifford
inequality, restored displayed \(\qquad\) separators, the exact
Hamilton-quaternion convention in the negative control, and the
freezing of all reference factors in the mass/coarse extension.

The reviewer also identified that an even-physical-source estimate
cannot merely be multiplied by a colored-source exponential to
cover odd-physical/odd-colored sectors. The author now bounds those
mixed coefficients separately and includes the complete all-parity
envelope (27a). **The reviewer supplied the formula and its
Jensen/Young proof for (27a); that corollary is a substantive review
contribution and is not represented here as independently reviewed
by its own proposer.** The coordinating agent separately confirmed
the complete Jensen/Young calculation and records that bounded review
separately. All other mathematical checks listed above are the
reviewer's independent verification of the source author's argument.

## Additional original-source provenance checked

The six mirrored sources identify their own immutable commits and
pass the verifier's Git-blob checks. Two further linked originals
were checked directly during this review:

- Original PR75 prescription:
  commit `437bce05fdfb2d49052d14d78b1ffa0555028145`,
  path `n1/research/team_20261124/b08/README.md`,
  Git blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
  This fixes the electric current, sixteen current/probe tags,
  original time prescription and the two trace contractions.
- Actual stationary-coordinate construction:
  main `a4d470c9c68d30df6db51bd42ad8749dffe54de9`,
  path
  `n1/research/stage40_followup_20261124/integration/curved_relative_stability.md`,
  Git blob `7798e91f3ed1fc24d4f8adff3694c9d091bdb412`.
  This fixes the \(+i\,u\cdot\sigma/2\) coordinate and the original
  strict stability and unique stationary point used by the
  actual-law source.

**Decision:** accept the source packet at its explicitly conditional,
lifted-normalized first-step scope, with the attribution and separate
check of reviewer-supplied (27a) recorded above. This review neither
closes frozen B08 nor changes any milestone score.
