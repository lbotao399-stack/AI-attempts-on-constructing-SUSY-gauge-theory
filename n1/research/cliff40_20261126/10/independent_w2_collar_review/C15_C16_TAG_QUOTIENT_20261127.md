# Finite tag-law and ordered quotient checks (2026-11-27)

## C15: retaining an overlapping tag does not remove the score

Replay: `python3 -I c15_retained_tag_score.py` and
`python3 -I c15_retained_tag_sensitivity.py`. The arithmetic uses the previously
inspected straight three-link connector, L=3, J=4, terminal +I, and the original
roll law. The check enumerates its tag weights, not fine gauge fields. The
fallback mass of the predictor -I is exactly m=34295/4782969. With u=exp(-2z),
the common-normalizer-scaled likelihood is 1-m+mu and the posterior minus
weight is p=mu/(1-m+mu). The covariance of the minus indicator with the mark's
score is -2p(1-p), strictly negative on the checked interval. With both
affected sites summed, retaining a strictly positive tag admits a positive
lower bound. For a finite graph summing normalized tags and nonnegative body,
the product of the per-edge positive minimum noise factors suffices for
support. The product need not be volume-uniform and does not control a signed
Grassmann-normalized denominator. A centered signed mark at u=1/2 gives
exactly zero against the same positive two-class law.

## C16: fourth ordered derivative of a signed quotient

Replay: `python3 -I c16_signed_quotient4.py`. Tag four occurrences (not
necessarily four distinct physical links). A disjoint-subset Leibniz expansion
with square-free mark variables gives
`R_S = (N_S - sum(D_A*R_(S-A) for nonempty A subset S))/D_empty`.
At order four the corrections split by A size as 4/6/4/1. Do not collapse
occurrences to a physical-link set; ordered source increments need not
commute. The exact signed two-history counterexample has constant bare
observable on each history, D0=3, two normalizing scores 2/3 and 7/3, and
fourth quotient derivative 1520/27. Recurrence and independent nilpotent
geometric inversion check all 16 coefficients; a zero base is rejected.
This is a counterexample to using the open word's derivatives alone, not a
measurement of the native C16 coefficient. Native acceptance still needs
numerator and denominator jets under the same conditioned law, including
ordered contacts, and uniform inverse-denominator control. No milestone or
score change is asserted.

## Exact replay output

```text
== c15_retained_tag_score.py ==
fallback -I predictor mass: 34295/4782969
best cost: 68590/4782969 > predictor_cut 1/1000
Z times one-edge marginal likelihood: 9531643/9565938
posterior -I predictor mass: 34295/9531643
marginal score minus common -dlogZ/dz: -68590/9531643
mark-score covariance correction: -651423099320/90852218279449 -0.007170139724231186
Z times retained-positive-tag site-summed likelihood lower: 5/43046721
== c15_retained_tag_sensitivity.py ==
ZL 19043195989/19131876000 31819495583/31886460000 [0.995364803169, 0.997899910589]
posterior 48499989/19043195989 485006749/95458486749 [0.002546840826, 0.005080813299]
score_without_Z -970013498/95458486749 -96999978/19043195989 [-0.010161626598, -0.005093681652]
cov -92125557552033040000/9112322692409008589001 -1842485094116688000/362643313475465688121 [-0.010109997271, -0.005080708855]
site-summed, retained valid predictor lower ZL: 2357/28697814000 8.213169128491808e-08
same-law signed centered mark cancels exactly at u=1/2
== c16_signed_quotient4.py ==
NATIVE_SIGNED_DENOMINATOR_ZERO
labels ('e0', 'e0', 'e1', 'e2') D0 3 scores 2/3 7/3 R4 1520/27 two-way-coefficients 16
```

## Input artifacts

```text
4863417eb64bec59c33af477ce9312827ced56c6295c32ee988a917cbcab811c  c15_retained_tag_score.py
a2b96feca9c4ef0a9f199fb5012d4289256d99369840e696a1efbfe76fd68ab1  c15_retained_tag_sensitivity.py
730ce9b07f0dd665e4cf30ab217c838eda07bab0061d5c18482f2ba715e8d92d  c16_signed_quotient4.py
```
