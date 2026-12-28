# Certified same-radius budget at the original N=432 negative field's mass

This supplements `ramp_lift.md` without changing its reviewed proof.
Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro,
delegated agent `/root/denominator`. The evaluation uses exact rational CPU
arithmetic, not an ensemble simulation or a floating-point certificate.

The original certificate is
`n1/research/stage45_wilson_homogeneous_sign_20261128/verify_homogeneous_sign.py`,
with its proof `homogeneous_negative_pfaffian.md`, read at
`e5bb30e5900fd62b7ee42264d974b0359404d75d`. Its parameters are exactly

\[
 N=432,\quad V=432^4=34828517376,\quad
 m=-t_0=-\frac{9820671690445}{10^{17}},\qquad
 0<t_0<\frac1{5184}.
\]

Use the new comparison with `a=4/7`, `epsilon=49/V`,
`u=t0+49/V`, and `B=2(u-3W_sp/7)_+`. Its full canonical pair cost is
exactly `3135/3136 < 1`, so the original source radius `h=2` is unchanged.
For this **particular fixed auxiliary partition** `Z_*`, the theorem gives

\[
 Z\ge e^{-E} Z_*,\qquad
 {\int M_{1/2}\,d\gamma\over Z}\le e^E,\qquad
 {Z\over Z_{\rm abs}}\ge e^{-E}.
\]

The verifier certifies the following rational enclosure:

\[
 42.2963138369 < E < 42.2963138370 < 42.30.                \tag{1}
\]

It also certifies `exp(42.30) < 2500000000000000000`. Thus the actual
original thermal integral, at the same mass as the pointwise negative
certificate and at every positive Wilson coupling, satisfies the explicit
finite bounds

\[
 \boxed{\quad
 {\int M_{1/2}\,d\gamma\over Z}<2.5\times10^{18},\qquad
 {Z\over Z_*}>4\times10^{-19},\qquad
 {Z\over Z_{\rm abs}}>4\times10^{-19}.
 \quad}                                                    \tag{2}
\]

These are intentionally reported as weak finite guarantees. They prove
neither that the actual average sign is small nor that this mass is the
physical tuned Ward mass. They do apply at the same finite mass and
regulator as the original sign obstruction, retaining the complete gauge
integral and all zero and saturation coefficients. No probability is
assigned to the single negative field.

For comparison, the **previously published** spatial-projection formula,
evaluated at its own prescribed `u_old=t0+128/V`, has certified exponent

\[
 3503058.750 < E_{\rm old} < 3503058.751.                  \tag{3}
\]

This compares bounds on logarithms. It is not a measured ratio of physical
partition functions; the old and new positive auxiliary partitions differ.
The new theorem's remaining term `V t^(5/2)` still prevents a uniform
claim along a trajectory with `t` of order `1/log N`.

## Exact arithmetic certificate

Run on CPU:

```sh
python3 -I -B verify_ramp_at_witness.py
```

The implementation uses only Python's standard library and `Fraction`:

1. It checks the rational tangent-addition identity underlying
   `pi=16 atan(1/5)-4 atan(1/239)`, then brackets both arctangents by the
   adjacent alternating partial sums of orders 12/13 and 6/7. This proves
   `3.141592653589793 < pi < 3.141592653589794`.
2. For `exp(x)` it takes the positive Taylor partial sum through degree
   `d` and bounds the remaining sum by its first omitted term divided by
   `1-x/(d+2)`. Degrees 32 and 180 are used for the small exponential
   constants and for `exp(42.30)`, respectively.
3. Square roots are bracketed by adjacent multiples of `10^(-22)`, using
   integer square roots and checking the squares by exact rational
   inequalities.
4. The new and inherited pressure expressions are monotone in their
   positive constants, so the outward brackets certify (1) and (3).

All assertions are rational. The JSON output separately labels optional
floating-point readouts as display only. The analytic theorem supplying
the original physical measure bound is `ramp_lift.md`; this program only
certifies its explicit constants at the stated physical regulator.
