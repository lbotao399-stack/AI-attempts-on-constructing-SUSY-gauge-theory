# Review of the original-mass tree reduction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Task overlap-adjoint-20261205, input main
**7beccd82786addc38e44f9d60b9744d926c17701**.
The author records distinct internal Codex GPT-6 Luna AI
reviews below. None is human refereeing or formal verification.

## 1. Proof reviews

| Reviewer | Last reviewed commit | Accepted calculation |
|---|---|---|
| /root/overlap_probe_entropy24 | 409b75472323b706aff2cdb62360bde6af79547f | [Target](overlap_thermal_probe_target_dec24.md), [moving matrix](overlap_thermal_probe_strip_dec24.md) and [conditional passage](overlap_thermal_probe_passage_dec24.md) |
| /root/thermal_probe_pair_24 | 9fab092c1ba1980dfb0e3f919556125c335a3c76 | [Joint products](overlap_thermal_probe_products_dec24.md), [levels](overlap_thermal_probe_levels_dec24.md) and [equal-child reduction](overlap_thermal_probe_diagonal_dec24.md) |
| /root/thermal_probe_series_24 | 52881df8c0b9ef9de24d7bff1643f7360ba11985 | [All three paths](overlap_thermal_probe_rows_dec24.md) and [full exterior series](overlap_thermal_probe_series_dec24.md) |
| /root/thermal_probe_scope_24 | 35305139d721566e87b44a82f53af3582a0a8150 | [Positive test](overlap_thermal_probe_positive_dec24.md) and scope through the first finite check |
| /root/probe_log_review_24 | bc1543580f528a59c338f8772ccadc2867130960 | [Compressed logarithm](overlap_thermal_probe_log_dec24.md) and [slab change](overlap_thermal_probe_response_dec24.md) |
| /root/centered_sum_review24 | 4700023ec0570d1f4bf4df209b6458afc9830c49 | [The centered part across all widths](overlap_thermal_probe_centered_dec24.md) |
| /root/buffer_review24 | fd2238239f15198d46a76d0214c9b060bc55beec | [Conditional determinant at fixed buffers](overlap_thermal_probe_bridge_dec24.md) |
| /root/slab_entropy_review24 | 45db0d93d95783527c1919c5890e9f970194f474 | [Stopped entropy calculation](overlap_thermal_probe_entropy_dec24.md) |
| /root/rotation_chain_review24 | 761d155d02454b0fa6d9683c0f4e61cecb07ebff | [Rotation loss](overlap_thermal_probe_rotation_dec24.md), [exterior subspace](overlap_thermal_probe_outside_dec24.md) and [binary lengths](overlap_thermal_probe_chain_dec24.md) |
| /root/translates_step_review24 | f14210c2abbd1bbef8dc3f552028ac3908e98766 | [Common centering for translates](overlap_thermal_probe_translates_dec24.md) |
| /root/rank_descent_review24 | 8d7a7456e52d806494cf0092975b48fcd1a90d6d | [Rank against translated columns](overlap_thermal_probe_rank_dec24.md) and [sum over every ancestor](overlap_thermal_probe_descent_dec24.md) |

The high-spectrum estimate queried during the series review
uses $|D_m|^2-|D|^2=m^2(1-|D|^2)\ge0$. The explicit line
was added in **35305139d721566e87b44a82f53af3582a0a8150**.

## 2. Integration and finite checks

At **5265446a06e442ba05e485cf8ce0d2f0b7f7a59f**
/root/descent_implementation24 accepted the implementation
and integrated scope. The reviewer and author separately ran
these commands from the research directory or with this
directory prefixed to each script path.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B -W error check_overlap_thermal_probe_dec24.py](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [python3 -I -B -W error check_overlap_thermal_descent_dec24.py](check_overlap_thermal_descent_dec24.py) | 19,440 |

The author reran both with Python 3.14.3 after integrating
main **a3cf92d2c4fb0380368daf01a83568a8dcaebe96** and also ran
[the spectral check](check_overlap_path_spectrum_dec20.py)
and [the physical rows check](check_overlap_thermal_rows_dec23.py)
with the same flags. Both passed. The finite tests of rotation
entropy verify the change-of-variables identity. Connectedness
in the inequality requires the written proof on $\mathrm{SU}(2)$.

## 3. Scope of the result

On the [unchanged thermal law](overlap_thermal_probe_target_dec24.md)
at $e^{-B\beta}\le m\le e^{-b_0\beta}$ and $t=m/\sqrt{1-m^2}$,
the bound in [descent (1)](overlap_thermal_probe_descent_dec24.md)
applies to all ternary $b/u$ with $4\lceil\beta\ell^2\rceil\le u\le b\le N/32$.
The maximum is over arbitrary deterministic site data after
expectation. With $u$ the least ternary width through or above
$\beta^{5/4}$ the error is at most $C\ell\beta^{-1/8}$.
All ancestor cross terms are included. The remaining problem is
the positive reading $\mathcal X_u(t)$ itself. Polynomial decay
would suffice on $a/\sqrt\ell\le m\le a$ by [positive (6)](overlap_thermal_probe_positive_dec24.md).
The calculation retains all zeros, the original denominator and
thermal signs. It does not prove the small-cell decay, closure
of [C14.1](../../milestones/spectral_sources_1_11.md), or a
critical trajectory. Issue 305 stays open. Map 1.11.0 and
the grades are unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
