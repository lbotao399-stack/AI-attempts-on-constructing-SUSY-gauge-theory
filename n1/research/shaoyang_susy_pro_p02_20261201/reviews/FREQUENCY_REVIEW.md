# Distinct AI review: actual-current-relative error and endpoint scope

Reviewer: `/root/frequency_scope_review`, OpenAI ChatGPT, GPT-6 Astra Pro.
Human operator: Guo Shaoyang. This reviewer authored no primary P02 result and
was assigned after another reviewer identified the inherited frequency source.
This is separately tasked AI review, not external human refereeing or formal
verification. File-level SHA256 bindings are in `frequency_review_bindings.json`.

## Decision

Accept the bounded corollary in `complete_source_constants.md` (7)–(10) and
`endpoint_handoff.md` (5), including its dependency on the pinned actual
physical-frequency theorem. The complete-source constants and quotient bound
are consistent. No blocking mathematical objection was found in this assigned
scope. This decision does not close B08.3.3, B08.3.4 or B08.3.5 and supplies no
endpoint sign, determinant margin, regular mass witness or construction score.

## Exact inherited inputs and same-law application

I directly read PR #207 at full commit
`2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`, path
`n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md`,
and PR #247 at full commit `6cdea086509eac8902e4d9802f6fa7638901c949`, path
`n1/research/shaoyang_b08_endpoints_20261201/inputs/actual_endpoint_margin_scope.md`.
Their vendored copies have SHA256 respectively
`e8bd96de6996b9f74162ada5cdda9447e80a3d808db1eed83677974faca8189f`
and
`b989b909019efbd41181545b434f5d08f877f439de1de65690e08ffe1359bfa7`.
I checked every one of the packet's nine vendored inputs byte-for-byte against
the locally available declared Git objects, and recomputed their Git blob and
SHA256 hashes. This used read-only `git show`, with no fetch or repository
mutation. All nine matched `sources.json`.

The PR #207 theorem is stated for the original unconditioned Wilson–Majorana
thermal law, m=1/2592 and g_N^2=K/log N for each fixed positive K. Thus the
packet's K=1 and beta=4 log N are inside its domain. It covers t/N→1/3 and every
sufficiently large admitted period with 3 dividing N. The electric and magnetic
source rows use the original bare clover normalization, and both temporal spin
projections are covered uniformly. Applying the theorem to the normalized
full E+B direction and summing the two positive projections gives
c2(N/3)=exp[-mu N/3+o(N)], mu=log(2593/2592). The fixed vector norm and finite
spin sum do not change the logarithmic rate. PR #247 §3(7) independently states
this exact whole-current consequence and preserves both temporal contributions.

The original condition and current conventions retain the adjoint Majorana
field, all four spinor components, full SU(2) link integration, periodic spatial
conditions and the antiperiodic temporal seam. The positive law uses
Pf(CD_W)/Pf(C), without replacing it by an absolute Pfaffian. The new conditional
reference factors are used only inside the signed source construction; its
exterior is finally integrated with the actual exterior marginal. The two
histories in p=P/Z_N^2 and delta=hat_delta/Z_N^2 remain independently integrated.
There is no new source rescaling, electric-only substitution or selected-spin
replacement. This review checks application of the pinned frequency theorem;
it does not recursively reprove that theorem's pressure, entropy, curvature
and physical-transfer-band inputs.

## Constants and the exponent calculation

The source sewing bound has d=N/3−4, kappa=m^(-1)q^d, q=(1+m)^(-1).
The full five-slice internal link slabs have 19N^3 links each, and the source
error obeys e≤A(N) kappa^3 where at m=1/2592
A(N)=20737^2[64+1444 pi^2 N^6]. All dressing constants stay fixed in N.

For the original source rows, Clifford orthogonality gives squared Frobenius
bounds 96N^3 for chi, 48N^3 for the centered S derivative, 24N^3 for the
centered T derivative and 96 for the local full probe. The two derivative
slices occupy different fermion columns, so the two coefficients ±1/2 give
exactly the displayed half factor. Both C and C gamma_0 are unitary. The trace
estimate therefore costs the product of these Frobenius norms with no extra
spin multiplicity. Consequently the per-readout constants are
96, 48 sqrt(2), 48 times N^(3/2). The two independent-history product expansion
gives 4608 sqrt(2) N^3 and 9216 N^3 multiplying 2 kappa e+e^2.

In units of mu, kappa has rate −1/3 and the e upper bound has rate −1.
Thus kappa e has upper rate −4/3, while e^2 has faster upper rate −2.
All explicit remaining factors are polynomial in N. Hence E_P+E_D has upper
rate −4mu/3. The inherited full current squared has rate −2mu/3. Subtracting
these rates gives the claimed limsup ≤−2mu/3, also for the actual smaller
absolute errors, with log 0=−infinity. This argument uses an actual physical
current theorem; it does not infer a physical rate from a finite matrix.

The N≥600006 statement is solely e/kappa<10^(-12), relative to an inverse upper
envelope. Neither imported input gives a numerical onset for its asymptotic
current lower rate. Both reviewed documents explicitly refuse to transfer
600006 to the actual-current-relative result. That scope boundary is necessary
and is correctly preserved.

## Final signed-reality clarification

The final constants and handoff files explicitly take the real part of each
starred scalar after the complete original spinor contraction and exterior
integration, before forming the two-history products. I checked these final
sentences against their bound versions. For a real original scalar x,
|x−Re a|=|Re(x−a)|≤|x−a|, so every per-readout error bound, the six-term product
bound, the exponent comparison and the quotient bound remain valid. The signed
interval centers are now explicitly real. No physical source is projected to a
smaller spinor sector and no imaginary term is dropped before its full spinor
contraction. This clarification raises no objection and requires no new
physical or numerical hypothesis. The updated file hashes are bound in the
review manifest; the independent finite script and its output are unchanged.

## Endpoint and quotient scope

For |delta*|>E_D, the identity
p/delta−p*/delta*=[(p−p*)−(p*/delta*)(delta−delta*)]/delta
and |delta|≥|delta*|−E_D prove the stated quotient bound. It requires an actual
same-mass denominator margin. A sign follows only after the signed integrated
anchor dominates its own error. The packet supplies neither that signed anchor
value nor a determinant margin. Its positive-measure argument does not extend
to negative bare mass by changing the integration law. Opposite numerator
endpoint signs would still require an admissible chosen zero or controlled
regular residual sequence, as retained in the frozen B08.3.3–B08.3.5 clauses
which I read at PR #223 `c9db87beb60f435f279905616445aeb4fd897132`.

The earlier C notation collision was corrected to C_bound; the final reviewed
bytes retain the original charge-conjugation C. No remaining fix is requested
in this review's scope.

## Exact CPU validation actually performed

On the authorized RDC device, from private reviewer scratch:

```
python3 -I -B /tmp/p02-frequency-review-scratch/review_frequency_constants.py
python3 -I -B /tmp/shaoyang-susy-pro-20261201-p02/n1/research/shaoyang_susy_pro_p02_20261201/verify_complete_source_constants.py
```

Both final commands exited successfully. The independent reviewer script is
self-contained standard-library code with Gaussian-integer pairs and rational
fractions. It imports none of the primary verifier's algebra and has no
machine-specific path requirement. The coordinator may copy it unchanged to
`reviews/review_frequency.py` and its captured output to
`results/review_frequency.txt`. The portable replay command then is:

```
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_frequency.py
```

It checks 16 Clifford anticommutators, 36 six-plane inner products, two unitary
readouts, source constants 96/48/24/96, exact rate arithmetic, 378 rational
quotient cases, and the rational N=600006 kernel-envelope certificate. The
first private draft stopped on a bracket syntax typo before running any
check; it was corrected, and no mathematical assertion failed in the final
run. The primary verifier was separately replayed and reports its own shared
orbit-algebra dependency honestly. These CPU checks are finite algebra and
rational arithmetic; no physical Haar integral, asymptotic onset or signed
anchor was evaluated, and no GPU was used.
