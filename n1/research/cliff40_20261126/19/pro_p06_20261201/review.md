# Independent AI scope review: PASS within the bounded claim

Reviewer: /root/scope_review, OpenAI ChatGPT GPT-6 Astra Pro.
Human operator: Guo Shaoyang (guoshaoyang-pku).
This is a separately tasked internal AI mathematical review, not external
human refereeing or formal verification. The reviewer wrote no author files.
The coordinating author records the review below from the reviewer's signed
message after independent source reads, exact replay, and commit-hash matching.

Scientific commit reviewed:
6f6c515db7dfb4764676c818facfd443de7f069c.

Main input: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
PR #244 input: d5487df77d2434604d7d8a68dbdada8283f0f48d.
Frozen C14 criterion: b1ad828db63243a62941cc7416fe970710ffc654.

## Mathematical conclusion

No unresolved mathematical objection remains within the declared bounded
scope.

1. The collective two-endpoint estimate follows from the two operator-norm
   endpoints of Phi(X)=sum A_i X B_i, Schatten interpolation, and ordered-word
   Hölder on the same physical Hilbert space. Both operator rows and columns
   are essential. No physical/charged trace ratio occurs.

2. Arbitrary additional ordered physical spectator times are preserved.
   Coincident original Grassmann factors are multiplied before applying the
   exact source map. Active source labels share one fixed pair of times.

3. The physical smear-then-square source has a positive coherent kernel of
   rank six. All original integrated field coordinates remain. Its complete
   two-time source envelope is
   G(u)=1+36u+450u^2+2400u^3+5400u^4+4320u^5+720u^6.
   Every contact through saturation is retained.

4. The reciprocal and normalized-word bounds use the actual deformed
   physical vacuum on the SAME source radius. The clean u<=1/72 disk gives
   reciprocal norm below 5/2 and normalized-word norm at most 4B.
   Fixed physical real profiles have uniformly bounded discrete L2 budgets.

5. The local-density envelope asymptotic correctly fixes c>0:
   log(2)<=q^2 u_q^*<=log(2)+1/q.
   Its a^6 statement concerns this sufficient coefficient envelope. It is
   not an actual partition-zero asymptotic or a failure of C14.

6. The fixed-degree majorant and the actual Wilson kinetic contact are
   correctly separated from claims about the full interacting measure.
   The final section names the mixed-contact thermal sum still needed
   for a broader temporal-source extension.

The proof excludes generic colored temporal factors, unrestricted crossing
active-time pairs, conditional coarse-source norms, local-composite
renormalization, a tuned trajectory, and a continuum construction.
The complete frozen C14 acceptance is not satisfied. No score change
is justified.

## Corrections checked in the publication bytes

- The mixed-contact inequality explicitly retains k!.
- The exact elementary-coefficient equality is labeled pointwise with its
  Fock norm, before the gauge supremum.
- The 4B inequality includes the zero-budget case.
- Physical smear profiles are real; Majorana transpose is not silently
  replaced by conjugate transpose.
- The local a^6 asymptotic fixes a positive coefficient cost.
- The local a^-3 statement specifies a fixed nonzero nonnegative regular
  profile.
- Rank savings refer to the supplied literal feature expansion, without
  excluding alternative projective decompositions.

The reviewer independently derived the elementary-map proof and sharpened
the practical disk and envelope-root bracket. These refinements were
independently checked by the coordinating author before the scientific
commit. The prior same-slice spatial-kernel theorem is explicitly credited.

## Independent replay

Actual command executed through RDC on the authorized Mac, read-only:

~~~sh
python3 -I -B n1/research/cliff40_20261126/19/pro_p06_20261201/verify.py
~~~

No write flag was used. Exit 0; passed=true; the parsed JSON was exactly
equal to receipt.json under Python 3.14.7. The replay independently covered:

- 98 direct 24-by-24 Majorana Pfaffians and all 98 corresponding mass
  coefficients, including 49 coefficients with the theorem's AP seam;
- the complete six-mode contact and saturation coefficients at both times;
- periodic zero-vacuum saturation only as a boundary negative control;
- four noncommuting ordered-word checks;
- the opposite-row/column and pointwise-supremum countercontrols;
- the noncommuting rank-six spatial kernel;
- 19 source-dependent quotient coefficients;
- the exact rational Wilson convolution variance bound greater than 1/16;
- 128 falling-factorial checks and 17 immutable source-file hashes.

These checks establish their executed finite identities. The actual
gauge-integral and cutoff-uniform claims rely on the written proof.
No sampled gauge ensemble, continuum extrapolation, GPU, or Lean result
is inferred from the replay.

## Exact commit verification

The reviewer subsequently read each file using git show at
6f6c515db7dfb4764676c818facfd443de7f069c and matched it to the independently
reviewed or replayed bytes.

| File | SHA-256 |
|---|---|
| proof.md | f289e4daa2438b57f4a82222eaec09f6141ec34c7fbe5b0cc18598329b9b86b9 |
| scale_and_failed_routes.md | 552ac93c09844f048eecc4657f1f7a615d8a2e8c0f2959e0501880ffafd48da1 |
| README.md | 8a7dce0cca7c768a58c6e17a5f647f6a6bd7fb3a6d91e3ce349dc378127aa088 |
| verify.py | 2da488fada96a83652d1a1927f66b878a47fb16c0f8ff40eb4d6e5f629304e78 |
| receipt.json | e8e187721f36abce0e0a54ba22e50c2ba01a2507d731d3ca845a3dc341d011a8 |

The reviewer also read REPRODUCE.md at that commit. Its commands, independent
replay, negative controls, corrected attempts, and finite-versus-analytic
distinctions agree with the inspected work. Metadata checks are accurately
described as metadata checks.

## Disposition

Suitable for the requested bounded draft PR. No unresolved objection at
this scope was left by this internal AI review. It does not authorize a
merge, replace a maintainer's decision, claim external review, close #153,
or award C14 credit. The final publication commit adds this review and the
mechanically regenerated research-index count; the reviewed science bytes
remain unchanged.
