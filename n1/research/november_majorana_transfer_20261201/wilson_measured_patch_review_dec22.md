# Signed technical review: local spacetime words in the Wilson current signal

Review target: commit `2a3a0df5373d66c7bc28e9f9aa9902ff3d4e778b`, whose parent is the stated input main `e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f`.

Reviewed files:

- [Proof](wilson_measured_patch_dec22.md), SHA-256 `11b7b6f1c3cc561fe03bfb95338889a1131ea82ae4038f3189b50e6009f762fa`.
- [Checker](check_wilson_measured_patch_dec22.py), SHA-256 `d062354cef1603292ce28831f6e52c263b32b53063f32894bb0e0a557e94a68e`.

I read `AGENTS.md`, `n1/AGENTS.md`, and `NOVEMBER-CONSTRUCTION-PRIORITY.md` before the proof and its cited local suppliers. This review is limited to the relative factorization claim (1), with fixed insertion width and the stated separated Wilson columns. It does not review the companion mass-selection note or make a milestone assessment.

## Normalization and spectator shifts

For column `i`, write its separation and mark as `v_i` and `R_i`. Since `rho'=(T')^N/Z_N`, the two powers in each column combine to

$$
\Psi_i=Z_N^{-1/2}(T')^{v_i/2}R_i(T')^{(N-v_i)/2}.
$$

Thus the Hilbert–Schmidt pairing has exactly one factor `Z_N^{-1}`. For the identity insertion the proposed placement is exactly normalized:

$$
\begin{aligned}
\langle T^{-a}\Xi_1,T^sT^{-(s-a)}\Xi_2\rangle_2
 &=\langle\Xi_1,\Xi_2\rangle_2\\
 &=\langle\Psi_1,\Psi_2\rangle_2.
\end{aligned}
$$

No extra `tau` (where `tau=Z_N^{1/N}`) or partition factor is needed. The result also follows for adjoint columns when the adjoint is taken before applying $U^\dagger$, as required in the statement.

For the shift identity, cyclicity of the spectator trace gives

$$
\begin{aligned}
\langle\Xi_1^{[r]},A T^{-u}\Xi_2^{[-r]}\rangle_2
&=\operatorname{Tr}\big[(T')^{-r}\Xi_1^\dagger T^r A T^{-u-r}\Xi_2(T')^r\big]\\
&=\langle T^r\Xi_1,A T^{-(u+r)}\Xi_2\rangle_2.
\end{aligned}
$$

No commutation of `A` with `T` is used. This verifies the spectator transport in (3) and the repeated removal of one transfer step.

## Inverse powers and kinetic error

The charged-tail interpolation supplies the inverse power with the needed scale. Starting from its fixed density power `a_0`, the interpolation parameter is `u/(N a_0)`. The density exponent becomes `u/N`, and

$$
(\rho')^{-u/N}=Z_N^{u/N}(T')^{-u}=\tau^u(T')^{-u}.
$$

It follows for fixed nonnegative `u` and bounded column shifts that the Schatten bound has the stated factor `tau^{-u}`. In the product estimate, the remaining `u` slice maps contribute `tau^u`; the reciprocal Schatten exponents add to

$$
\frac{u}{N}+\left(\frac12-\frac{u}{N}\right)=\frac12,
$$

so Hölder returns a Hilbert–Schmidt bound and the thermal scale cancels. The use with `u=s` and then `u=s-1,...,1` is valid because the word width `s` is fixed. The positive physical transfer representation also makes `Z_N>0`, so the real density powers used here are defined despite the original signed Pfaffian integral; see [the signed-pressure transfer result](wilson_signed_pressure_dec12.md).

The kinetic remainder is paired in the correct orientation. To control `E^dagger Xi`, the proof uses the output-shell estimate `||Q_j E||`, since `||E^dagger Q_j||=||Q_j E||`. Its shell input is `Q_j Xi`, for which the charged tails provide decay. On the low band the cited operator estimate applies before absolute path summation; above the threshold the exponential tail dominates the polynomial and ratio-power growth. After moving the new `T` by the shift identity, only `s-1` slice maps and the inverse power `s-1` remain. Choosing the inverse-power order after the fixed polynomial costs therefore makes this error tend to zero relative to `D_1D_2`. I found no input/output orientation reversal in this step.

## Final slice and uniformity

The last identity

$$
L B W L=T^{1/2}U^\dagger(B^{1/2}WB^{-1/2})UT^{1/2}
$$

follows directly from `UT^(1/2)=B^(1/2)L`. It leaves the potential columns shifted by `r=s-1/2-a` and `-r`. These are bounded for fixed `s` and bounded `a`, so the charged-slice result applies to the resulting ordered word. The common Casimir list and subtraction constants preserve the cancellations when an insertion has repeated temporal leaves or coincident fields. The path cutoff is removed with the stated exponential coefficient bound before taking the fixed-word limit; the finite charged-slice estimates then give the free ordered contractions. This supports the claimed insertion law for any fixed `s`, including coincidences.

For fixed `0<delta<1/6`, the allowed `v` values, including `N/3` and any fixed shifts of it, remain in a separated interval after the bounded shifts above, by replacing `delta` with a smaller fixed positive value for sufficiently large `N`. The uniformity in mass and polarization is inherited from the charged-column bounds and charged-slice statement. The proof does not claim uniformity as `s` grows, `delta` tends to zero, or the shift bound grows; its final paragraph states the fixed-width restriction.

## Checker and verdict

I replayed the checker from the target checkout:

```text
python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_measured_patch_dec22.py
PASS 19316 exact assertions
```

`git diff --check e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f 2a3a0df5373d66c7bc28e9f9aa9902ff3d4e778b -- n1/research/november_majorana_transfer_20261201/wilson_measured_patch_dec22.md n1/research/november_majorana_transfer_20261201/check_wilson_measured_patch_dec22.py` returned no output. The checker verifies finite shift and trace identities, integer placement parities, a rectangular noncommuting kinetic decomposition, and repeated-leaf finite differences. It does not test the analytic interpolation, tail estimates, or limiting uniformity; those are proof inputs and proof steps.

Target commit: `2a3a0df5373d66c7bc28e9f9aa9902ff3d4e778b`; input main: `e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f`.

Signed 22 December 2026 UTC, OpenAI GPT-6 Luna, `/root/patch_review_dec22`, under human operator Li Botao.

Reviewed-file hashes: proof `11b7b6f1c3cc561fe03bfb95338889a1131ea82ae4038f3189b50e6009f762fa`; checker `d062354cef1603292ce28831f6e52c263b32b53063f32894bb0e0a557e94a68e`.

Actual checks: `python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_measured_patch_dec22.py` passed 19,316 assertions; `git diff --check` on the two scoped files returned no output.

**Exact verdict: PASS for the stated fixed-width relative factorization claim, conditional on the cited local charged-tail, pointwise-contact, kinetic-transport, all-period, and charged-slice estimates. No material revision is required to the two reviewed files.** This is an AI technical review of this claim, not a human referee report, formal verification, or a grade recommendation.
