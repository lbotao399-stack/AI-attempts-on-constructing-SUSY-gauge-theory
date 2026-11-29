# Independent review of the complete joint temporal kernel

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/joint_physical_34`, distinct from the kernel author
`/root/joint_kernel_34`. This is an internal AI analytic review and
independent replay, not external human review or formal verification.

**Disposition:** the analytic kernel calculation and its stated signed
enclosures pass review. They do not establish a physical Ward endpoint,
determinant exclusion, tuned mass, asymptotic family, or score increment.

## Frozen bytes reviewed

The paths below are relative to the adjacent `kernel/` directory.

| File | SHA-256 |
|---|---|
| complete_joint_temporal_kernel.md | 9b2d7b8a2988156bf31f9d90b9aa96eb7492cd4a31fb1ced1082a24654603067 |
| verify_joint_temporal_kernel.py | 36522e766b9457d4685bdf4430fc061d69e010e25621f2fe121df96b17ca10c1 |
| joint_temporal_kernel_checks.json | f108f021c527296c347c39075e9f5ef75ec3c382ac6e4e99c727a409f76a55a0 |
| source_registry.json | 5dad1f1c2c9fde37ee23c9cbf97240e6f00782686b6ed7e5813c9ebd5c255fc0 |

The six registered supplier paths, Git blobs, and byte lengths match
the independently retained complete input tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`, which reports
`truncated=false`, at PR 215 commit
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`.

## Analytic checks

The complete proof was read, with the following points checked
independently.

1. The common half-power representative uses the same left and right
   polar unitaries for every even source width. This includes odd
   admitted periods because padding by an even width does not change
   either thermal parity. The proof does not differentiate that
   fixed-parameter conversion.

2. Direct multiplication of the weighted columns gives equation (5)
   with the original unequal arcs \(N-t-8,t-8\) and the modular
   difference \(u-s\). Its matrix positivity follows from a complete
   squared norm; no sign of a heterogeneous entry is inferred.

3. The partial-fraction identity in equation (9) was independently
   expanded to zero. The primitive and its two endpoints give the
   displayed convolution coefficients. Independently integrating the
   zero-point rational kernel gives
   \[
   \frac1{4\pi}\left(\frac23-\frac{2\pi}{9\sqrt3}\right)
   =\frac1{6\pi}-\frac1{18\sqrt3}.
   \]
   Positivity, evenness, total mass \(1/9\), and the squared
   one-history Fourier multiplier follow from the full convolution.

4. The weighted Hilbert--Schmidt integral is justified by strong
   continuity and integrability of the scalar density. The double
   integral is absolutely bounded by the product of the two complete
   source norms times \(1/9\), so the Fubini step applies before any
   finite auxiliary calculation.

5. Expanding the complete three-column Gram determinant gives
   equation (12), including its division by the actual nonzero first
   column norm. The second moment is the convolution moment, not the
   first moment. Both covariance factors are nonnegative; no strict
   variance or cutoff-uniform lower bound is claimed.

6. The positive complement in equation (16) gives the second signed
   enclosure (17). The full mixed \(\gamma_0\) current moment remains
   independent of the ordinary current moment. The two-history
   multiplier in equation (11) is distinct from the one-history
   square in equation (10).

7. The original full source map, cubic terms, coherent contacts,
   oriented Pfaffian, complete normalization, and connected parameter
   responses remain in scope. PR 211's coefficient bounds are used
   only for the originally declared raw functions. They are not
   asserted to bound the new nonlocal modular moments.

The opening equation reference was corrected from (14) to (12)
during review. The determinant discussion now identifies its six
permutation terms before combining the equal off-diagonal terms.
No remaining analytic discrepancy was found in the frozen proof.

## Independent code inspection and replay

The full verifier was inspected. Its canonical anticommutators use
all six modes and all 64 Fock states. Its four coherent outputs keep
the prescribed adjoint signs. Its auxiliary cubic mark retains the
ordered contact term. The complete 192-state fixture exercises both
thermal arcs, exact modular phases, signed source covariances, and
the nonfactorizing \(\gamma_0\) moments. The final complete-source
fine/coarse commutator check applies to both the linear source and
the source with its cubic term.

The general-norm determinant probe is tested through its first
moment, second moment, and full centered inequality. The
two-history multiplier is checked separately from the one-history
square. The strict-Wronskian zero-variance fixture is correctly
used only to test the variance claim's necessary scope; it is not
a physical Wilson endpoint.

The independent command
`python -I -B kernel/verify_joint_temporal_kernel.py` passed all
**five exact method groups** and all **six immutable-source pins**.
Its standard output was byte-identical to the frozen
`joint_temporal_kernel_checks.json` with SHA-256 recorded above.

No additional physical integral was evaluated by this replay.
The finite auxiliary transfer systems test the algebra and
normalization. The actual signed centers, determinant margins,
relative errors, and required all-\(N\) mass family remain open.
The reviewed completion score remains \(1011/25=40.44\).
