# Review and reproduction of the physical mean estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
The starting main was **7ef0ee900968475625861842939283c2f11bac5a**.
The integrated main is **d703f1ed914352781f21ef6657534533da415794**.
The target is [adjoint overlap C14.1](../../milestones/spectral_sources_1_11.md).
The first missing estimate on that main was the probability
of the segment event under the subtracted tilt in
[the physical mass comparison (1)](overlap_thermal_flow_comparison_dec24.md).
The final [vacuum estimate](overlap_folded_vacuum_dec24.md)
and [source theorem](overlap_folded_means_dec24.md) are at
**4351caeae9a66ed6001991811f0010a789bba847**.
See also the [independent scope review](overlap_folded_scope_dec24.md).

## 1. Technical AI reviews

I record the following signed findings of distinct internal
OpenAI Codex GPT-6 reviewers under Li Botao. All are AI
reviews in the same model family. The claims are written
mathematical arguments with the cited upstream inputs.
There was no external human refereeing or Lean verification.

| Reviewer | Reviewed commit | Scope of pass |
|---|---|---|
| /root/folded_review | 0827b8adb2ebfaeb7fdf425a54f1e714f890d3b0 | [Folded count](overlap_folded_count_dec24.md) and [boundary transmissions](overlap_folded_ends_dec24.md). Multiple wraps, time seam, compression, exact rank loss and range of lengths |
| /root/folded_review | 1f7c7009d5b7334f73008099865a41149c01a944 | [Local bands](overlap_folded_bands_dec24.md) and [conditional transport](overlap_folded_transport_dec24.md). The reflected-count citation and statement about the two divisible lengths were clarified afterwards |
| /root/heat_audit | de35bd598a40ecf014d247cadec9ebd8de7cbaf7 | [Heat](overlap_folded_heat_dec24.md), [contracted trace](overlap_folded_trace_dec24.md), [force](overlap_folded_force_dec24.md), [iteration](overlap_folded_iteration_dec24.md), [pair](overlap_folded_pair_dec24.md). The variation retains the term $r q^2/a$ and the Gaussian maximum uses a polynomial period. The pair exponent is $1141/400<29/10$ |
| /root/heat_audit | e0a467a4f87b4fea2e90a581f49acd372b397175 | [Locality](overlap_folded_locality_dec24.md) and [scale change](overlap_folded_scales_dec24.md). Real frame comparison, complex affine gauge, derivatives through order six, fixed weights, half-time split and force commutator. Review verified the clarification to fixed real coefficients and deterministic slots |
| /root/heat_audit | b1cfa4f32916622cd846b92ce611b3d7d0aeab85 | [Finite depth](overlap_folded_depth_dec24.md). The estimate at scale increase holds pointwise at the fixed inner time. A consecutive string costs the extra eighth power only once. Both final exponents are strictly below $-7/2$ |
| /root/folded_review | 215f132b325e4582dce2f85bf2427f523bdbdabe | [Patches](overlap_folded_patches_dec24.md) and [divergence](overlap_folded_divergence_dec24.md). Period comparison, smooth masks, all reflected derivatives, shared time endpoints, collar, both orders of force length and rejected neighbors |
| /root/folded_review | 4351caeae9a66ed6001991811f0010a789bba847 | [Vacuum](overlap_folded_vacuum_dec24.md) and [means](overlap_folded_means_dec24.md). Both sides include the discarded band error. Jensen at zero restricts to positive density. The review checked the descent, all spectral parts, saturation, shared connectors and the entire tail |

The first two reflected calculations give separate bounded
results. The unrestricted ratio uses the local band and
velocity argument. Estimating the original logarithms in
the two integrals separately had insufficient precision.
Likewise the factor $R^{3/2}$ per derivative in the first
iteration bound alone would exceed the available power.
The gain on consecutive steps and the separate smooth
estimate for constants are used in the proof.
In the last review the optional quadrature for Lipschitz
profiles initially lacked a bound on those Lipschitz constants.
The reviewer verified the added hypothesis and the oscillatory
counterexample at the listed commit. The theorem for bounded
profiles uses the discrete mixed sums.

## 2. Commands and finite checks

I used Python 3.13.2 with SymPy 1.14.0. Run from this directory
with the files at **3570ef949fb1a8abea54ee78602a72b396abd21f**.
The first checker and the inherited inputs are unchanged from
the earlier replays.

    python3 -I -B -W error check_overlap_folded_dec24.py
    python3 -I -B -W error check_overlap_folded_transport_dec24.py
    for part in frames form floor
    do
        python3 -I -B -W error "check_overlap_path_${part}_dec20.py"
    done
    python3 -I -B -W error check_overlap_thermal_rows_dec23.py
    for part in density descent probe flow flow_local_conditionals
    do
        python3 -I -B -W error "check_overlap_thermal_${part}_dec24.py"
    done

| Check | Passed |
|---|---:|
| [Folded paths and boundary algebra](check_overlap_folded_dec24.py) | 77,713 |
| [Scale weights, mask signs, singular Majorana example](check_overlap_folded_transport_dec24.py) | 14,023 |
| Path frames | 285,008 |
| Path form | 11,268 |
| Singular floor | 18,471 |
| Thermal rows | 95,146 |
| Thermal density | 9,196 |
| Thermal descent | 19,440 |
| Thermal probe | 42,653 |
| Thermal flow | 190,430 |

The inherited local-conditional script additionally reports
90 polynomial locality cases, 402 scalar evaluations including
387 numerical polynomial comparisons, and 2,816 exact
conditional support and product comparisons.
The new tests include exact quaternion derivatives and an
explicit 12-slot overlap-circle example with four zero modes.
The term with a derivative of the mask in the test is nonzero.
The finite identities and arithmetic do not prove the uniform
heat, locality, entropy or integration bounds.

The score remains a separate assessment. No Wilson or native
status change, critical tuning, interacting reconstruction or
supersymmetry conclusion is sought in this research packet.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
