# Independent internal AI review: interacting time bound

27 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: separately tasked `/root/b08_force_signal`.
Scientific input: `74550a0e38db543b07de0ee34fc4efd85aec0222`.

**Accepted at the stated bounded scope.** This is an internal AI analytic
review and exact finite replay. It is not external human refereeing or
formal proof-assistant verification. The reviewer selected the broad
task and suggested retaining the connected subtraction and checking the
centered-difference constants; the author supplied the calculation,
proof, and verifier.

## Analytic checks

The inherited physical strip identity and its source adjoint give
`-ell_2 G^{S_0,S_0}` as the complete nonnegative trace in equation (5).
The sums over both ordered state pairs and every spinor component are
essential for time-reflection symmetry and monotonicity towards `N/2`.
The proof retains those sums, all multiplicities, and the original
antiperiodic source dictionary. No physical excitation gap is used.

The two-step source commutator in equation (8) produces exactly
`sinh(log(lambda_j/lambda_k))`, whose square multiplies the positive
trace. Its equivalent time expression has shifts by **two** and factor
`1/4`. This is consistent with the inherited centered difference.

For every integer `r>=2`, convexity of `sinh` proves equation (10).
The displayed Chebyshev coefficient identity provides an independent
algebraic check: after subtraction the quadratic coefficient is
`r^2(r^2-4)/6` and all higher coefficients are nonnegative. At `r=2`
the estimate is an equality. The long-time multiplier is therefore an
upper bound for every term of the actual full trace. The continuum
energy multiplier would have the wrong inequality direction.

For `3|N`, `N>=18`, `r=floor(N/6)` has `t-r>=3`, `t+r<=N/2`, and
`N/r<=7`; the largest ratio is attained at `N=21`. For `6|N` the ratio
is exactly six. Every shifted source strip remains disjoint and no
thermal seam is crossed. Monotonicity then proves constants49 and36.
The earlier macroscopic time in the final bound cannot be replaced by
the original time without additional dynamical information.

Inserting this upper bound into the previously proved positive Gram
keeps `-s_2^2` inside the braces. Since `c_2>=0`, it preserves the
inequality direction and gives nonnegative braces. The exact Ward
identity then gives equation (4) for the original determinant. When
`c_2=0` the mixed row vanishes, so no division or exceptional case is
hidden. The fully integrated Ward identity retains all cubic-source
cross terms; it is not applied inside an unintegrated coincident product.

The raw-amplitude homogeneity is correct: both sides of equations
(3) and (4) have degree four in the original two-point amplitudes.
The common physical partition cancels. Both coarse copies remain
independent; a same-field product has not been substituted.

## Response obstruction and finite replay

I independently evaluated the complete ordered derivative in equation
(19), using rational arithmetic and its fourteen Duhamel summands.
The trace is `8193/1048576` and its derivative is
`-2739529/1048576`. Both the derivative matrix and its difference from
the transfer are positive semidefinite. Thus the proposed relative
fourteen-factor estimate fails. The full four-state odd-source embedding
preserves this failure. This is an auxiliary algebraic counterexample
to a general inference, not a counterexample to the Wilson theory.

The frozen command actually run by this reviewer was:

```sh
python3 -I -B verify_interacting_time_smoothing.py --check
```

It returned `PASS: 124 named exact assertions; frozen certificate matches.`
I inspected the script, including its complete 64-state/four-spinor
thermal sums, both orientations, exact centered multiplier, mixed Gram,
source pins, and negative controls. The `--check` mode compares the
existing certificate and does not regenerate it. The companion receipt
records the reviewed file identities. Repeated executions and matrix
entry visits are not reported as additional scientific checks.

## B08 boundary

This proves a derivative power gain for the actual integrated current.
It does not prove the macroscopic size of the remaining supercurrent
selfcorrelation, smallness relative to the current Wronskian, a lower
determinant margin, connected mass/coupling response, endpoint signs,
or an admitted critical trajectory. The negative response control is
particularly relevant: an upper inequality at each real mass cannot be
differentiated into the missing derivative inequality. B08 stays open;
no milestone or score change is supported by this component alone.
