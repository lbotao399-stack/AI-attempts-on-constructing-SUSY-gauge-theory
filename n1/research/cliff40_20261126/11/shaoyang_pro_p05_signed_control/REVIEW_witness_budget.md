# Independent AI review: exact budget at the N=432 witness mass

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
Human operator: Guo Shaoyang. Distinct-agent internal AI mathematical and
reproducibility review; not external human refereeing or formal verification.
The reviewer did not author the budget evaluation or verifier. The analytic
premise is the separately reviewed `ramp_lift.md`; this review certifies the
stated finite evaluation and its scope.

## Decision and reviewed versions

Accept the exact rational enclosure and its consequences at the original
N=432 negative-field mass. It is a bound on the original full thermal integral,
including all canonical source degrees and saturation. It is not a sampled
average sign, a probability assigned to one field, a physical tuned-root
certificate, or a thermodynamic result.

| Reviewed file | SHA-256 |
|---|---|
| `witness_budget.md` | `912fd2a4da1a59e8539b2e11acd13e63949c5e09901ca877ee38fcd984189c3c` |
| `verify_ramp_at_witness.py` | `e90e105bcb56b5d699e0adfffb2065bbd7719245f603f6c3eab02117ed1fd7cc` |

The imported analytic ramp proof remains the version reviewed under SHA-256
`2161574f3afffef1cf09ad191daaae8cda7f63edf8ddd6d73cb7872051b9feb9`.

## Arithmetic and interpretation checks

1. The exact quaternion/spectral certificate's mass is retained as
   `9820671690445/10^17`, with `N=432` and `V=34828517376`.
   The chosen auxiliary pair is specifically `a=4/7,c0=49`, so its ramp is
   `2(t0+49/V-3W_sp/7)_+` and its canonical pair cost is exactly
   `3135/3136<1`. No auxiliary partition is interchanged in the denominator claim.
2. The product of four factors `1+i/5` and one factor `1-i/239` has equal
   positive rational real and imaginary parts. The displayed elementary angle
   bounds keep the angle strictly between zero and `4/5<pi/2`. Thus the
   Machin tangent identity uses the correct branch. The alternating sums of
   counts 12/13 for `atan(1/5)` and 6/7 for `atan(1/239)` have the correct
   lower/upper orientations, including the minus sign in front of the second
   arctangent. Their enclosure rigorously contains pi between the two stated
   rational decimal endpoints.
3. For every positive exponential used, the finite Taylor sum is a lower
   bound. After the first omitted term, the successive ratios are at most
   `x/(degree+2)<1`; its geometric majorant is therefore a valid upper bound.
   Degree 180 bounds `exp(423/10)`, independently of any floating-point library.
4. `isqrt(floor(x*10^44))` gives the exact lower square-root grid endpoint;
   the code checks both squared inequalities. All pressure factors are positive
   and monotone in the enclosed pi, exponential, and square-root inputs, so
   the endpoint propagation has the correct direction.
5. The inherited old exponent is evaluated at its own prescribed
   `u_old=t0+128/V`, rather than mixing the old and new reference parameters.
   The term `V*u_old*(128*pi*u_old)^(3/2)` is exactly the published bulk term.
   The comparison concerns logarithmic proof bounds; it does not measure a
   ratio between the two auxiliary partitions.
6. Since `E<42.30` and the exact upper enclosure gives
   `exp(42.30)<2500000000000000000`, the original source ratio is strictly
   below `2.5e18`, while both `Z/Z_*` and `Z/Z_abs` are strictly above `4e-19`.
   This remains a weak finite guarantee. It gives no upper estimate on the
   actual average sign and does not assert that the true sign is small.

## Independently executed replay

```sh
python3 -I -B /tmp/shaoyang-susy-pro-20261201-p05/n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/verify_ramp_at_witness.py
```

Exit code 0; status `PASS`. The exact assertions establish

\[
 42.2963138369<E<42.2963138370<42.30,
 \qquad 3503058.750<E_{\rm old}<3503058.751.
\]

All assertions use rational arithmetic. Optional `float` conversions occur
only in the explicitly labeled display output, after the exact assertions.
No numerical gauge integration was run or inferred. The theorem's domain is
the original finite thermal law for the stated mass, at every positive Wilson
coupling. Its remaining `V t^(5/2)` cost still prevents a uniform conclusion on
a logarithmic critical-mass sequence. No unresolved mathematical or arithmetic
objection was found at this scope.
