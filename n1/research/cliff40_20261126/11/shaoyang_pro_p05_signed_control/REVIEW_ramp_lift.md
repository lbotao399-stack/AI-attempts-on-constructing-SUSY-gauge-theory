# Independent AI review: ramp comparison with the unchanged source radius

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
Human operator: Guo Shaoyang. This is a distinct-agent internal AI mathematical
review. The reviewer did not author the ramp theorem or verifier. It is not
external human refereeing, cross-model review, or formal kernel verification.
Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; inherited source interface
also inspected at the PR246 source head specified in the theorem.

## Decision

Accept the all-field finite-regulator integrated theorem on its stated domain:
original `N^4` Wilson–Majorana thermal regulator, `N>=3`, `0<=t<=1/2592`, original
bare gauge action, canonical source weight `h=2`, and original signed thermal
normalization. The positive spatial ramp is an auxiliary comparison only.
The source envelope, negative-sector upper bound, and denominator comparison
hold with the displayed explicit exponent. They include physical Pfaffian zeros
and full saturation. They do not establish a physical tuned Ward root, a
conditional-history transfer, full physical source-dictionary membership, or a
uniform limit at `t` of order `1/log N`.

| Reviewed file | SHA-256 |
|---|---|
| `ramp_lift.md` | `2161574f3afffef1cf09ad191daaae8cda7f63edf8ddd6d73cb7872051b9feb9` |
| `verify_ramp_lift.py` | `7a6ec5cd249c671d98268209c9040e3c617f6558468c7b607e6356cf82830a52` |

## Independent analytic checks

**Green bound for all periods.** The chord bound is
`w(p)>=8|n|^2/N^2` on centered integer representatives. Selecting a maximum
coordinate gives a valid eightfold shell overcount, including ties and the
extra endpoint for even periods. Successively bounding a decreasing even sum
by its central value plus twice the integral gives the coefficients `1,6,12,8`
in the three remaining coordinates. Using `N>=2H` gives exactly equation (6).
Jensen applies in the stated direction because `x -> 1/(1+x)` is convex:
`1/(1+sum x_i^2) <= k^(-1) sum_i 1/(1+k x_i^2)`.
Thus the stated one-dimensional integral bounds on `I_1,I_2,I_3` are valid.
The resulting rational expression decreases with integer `H`, including the
harmonic-sum term divided by `H^2`. Independently recomputed at `H=25`, it is
`3404613966717/4647768125000 < 3/4`. This proves every `N>=50` analytically.
The 47 exact finite residue checks cover every remaining period `3<=N<=49`.
This is a full quantified proof, not an extrapolation from those 47 checks.

**Ramp and physical source metric.** On each spatial spectral value, both
ramp regimes give `H_*>=a W+epsilon` and `B<=2H_*`. Adding the positive temporal
form does not require commutation with the spatial form. The ramp is real,
symmetric, gauge covariant, and spin scalar, preserving the original charge
and gamma-five relations. Its strictly accretive interpolation fixes the
positive normalized Pfaffian orientation. I inspected the inherited
`negative_mass_spectrum/README.md` and `reduction.md`: their cofactor proof
requires precisely these properties, not the old sharp spectral projection.
The contraction, paired singular values, inverse-pair cancellation, and
polynomial continuation therefore apply to the new ramp. This justifies the
factor `3^k` and retains singular physical matrices and saturation.

Order reversal of the positive resolvent followed by the covariant heat-path
diagonal bound gives `3/(4a)+1/c0`. The periodic scalar zero mode contributes
exactly `1/c0`; it has not been removed. The physical antiperiodic sign remains
in the operator before taking the positive path majorant. Multiplying the
squared row bound by `3/4` gives exactly `15/16`, `3135/3136`, and `207/208` for
the three declared choices. Independently solving the source-admission condition
gives `c0>=12a/(16a-9)`; its thresholds are `24/5`, `48`, and `12`, respectively.
Every chosen pair is strictly inside the admitted region. No source radius is
reduced. The actual full physical source dictionary retains its original norm
and receives no unproved uniform bound.

**Physical denominator and occupation factors.** A time-local real spin-scalar
kernel changes the canonical `b=1-t+W_sp` to `b+B` and leaves the pairing and
inter-slice factors as in the inherited exact transfer representation. Here
`b` and `B` commute. The occupation ratio is the product of `1+B_j/b_j` over
unoccupied modes; it is between one and the full product. The same pairing
congruence, gauge-convolution sandwich, and Gauss-law restriction preserve
this order. Applying min–max to the positive compact transfers and raising
individual eigenvalues to the temporal power gives the stated partition
comparison with the original signed denominator. No invalid order for powers
of noncommuting matrices is used.

**Riesz exponent.** Maximizing `y exp(-s y)` gives
`(u-x)_+ <= exp(su-1) exp(-sx)/s`. The spatial heat trace has all six canonical
spin/color components. The scalar lower dispersion `8|n|^2/N^2` gives
`6(1+N sqrt(3pi/(8s)))^3` for the basic ramp. Substituting `s=5/(2u)` and the
factor `2/(1-t)` gives exactly `24 exp(3/2)/(5(1-t))` in (3), and replacing the
spatial slope by `1-a` gives (13). The expansion inequality
`(1+x)^3<=4(1+x^3)` gives (14). The claimed ratio of old/new expanded bulk
coefficients is algebraically correct. This comparison improves explicit
proof constants while leaving the power `V t^(5/2)` unchanged.

## Independently executed exact check

Executed on the already authorized Mac with standard-library Python:

```sh
python3 -I -B /tmp/shaoyang-susy-pro-20261201-p05/n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/verify_ramp_lift.py
```

Exit code 0, status `PASS`. Observed results:

- 47 exact rational finite Green certificates; the analytic tail begins at
  `H=25` and covers all `N>=50`;
- 54 scalar ramp cases, nine noncommuting positive-form controls;
- exact source costs `15/16`, `3135/3136`, `207/208` and rejection of the invalid
  budget `39/32`;
- all 256 occupation subsets in the eight-mode control;
- 24 cofactor checks, including negative and zero bodies, with exact saturated
  coefficient one on the zero-body example.

The small matrix/occupation controls are explicitly algebraic and are not
Wilson gauge samples. The decimal coefficient comparisons are explicitly
noncertificate displays. The analytic proof, together with its finite exact
residue set, supplies the stated all-regulator inequality.

No unresolved mathematical objection was found. The bound is useful as a new
explicit same-radius input, not as completion of C14. The extensive low-mode
occupation cost and matching to an actual physical tuned trajectory remain
outside the proved conclusion.
