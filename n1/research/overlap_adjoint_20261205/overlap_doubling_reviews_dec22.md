# Independent reviews of repeated thermal joins

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

The author compiled this record of separate read-only AI reviews
inside Codex. All reviewers used OpenAI Codex GPT-6 Luna.
The task is the original November adjoint half overlap and the
positive single-Majorana hierarchy in the directory of issue 305.
The first missing comparison was a log cost below one time
slice, $A=N^3$, for all bounded complex rank-$N^2$ updates.
The [two-half estimate (8)](overlap_common_sources_dec22.md)
alone pays $C r N(1+\log N)$ in addition to the surface term.

## Technical reviews

**Pass** at **c3a6706f56594e4619b30a751d0ffb68061c1453**
on [the single join](overlap_doubling_join_dec22.md) and
[the end estimates](overlap_doubling_ends_dec22.md).
The reviewer checked the noncommuting Schur factors, inverse-rank
transfer, sign and reflection choices, the trace $4g$ per cut,
and the length and exponent comparisons, including
$(k+1)^3(1+\log N)\le C A\beta^{-17/10}$. The review used the
cited supplier estimates and did not reprove each earlier input.

Independent reviewer /root/doubling_join_review.

**Pass** at **0e49ee88ea73a6ae07f6a5af00612bc67fffd68e**
on [the tree](overlap_doubling_tree_dec22.md) and
[the lower integral](overlap_doubling_integral_dec22.md).
The review checked the propagation of each exceptional output
space, the trace tail and the $b>N$ test. It checked the
invertible reference, coefficient bounds, second-order trace
restoration and the six-row substitution. These steps use
the successful-join restrictions on identical input types.
The reviewer raised the issue that an equal-length tree alone
does not cover the prescribed period. The separate period
and mixed-type comparison in the next proof addresses that issue.

Independent reviewer /root/doubling_integral_review.

**Pass** at **84656249ac8ee9efa95f4aae3805f7e589445de1**
on [the cycle proof](overlap_doubling_cycles_dec22.md) and
[the source bound](overlap_doubling_sources_dec22.md).
The reviewer checked the use of nonnegative columns in the
Schatten estimate, reversal classes, the exact weighted lengths,
occupancy-count duality and its entropy limit, disjoint pairings
and conditioning on both split variables, mixed term and rank
optimization. The period costs use the actual shifted partition
functions before the final cancellation. The scope includes
the pointwise supremum over bounded updates and the corresponding
unit-row word bound.

Independent reviewer /root/doubling_cycle_review.

## Scope review and finite verification

**Pass for the stated bounds only** at
**58af7d68c6fead38faa1f9daec13ba9962ef7ea4**.
The review checked the regulator, spin seam, saturation, retained
cutoff dependence and unchanged acceptance conditions. It found
no basis for a ledger change. C14 still lacks cutoff-uniform
physical-resolution integrability. C18 needs common-history vacuum
extraction and normalized physical-source control through the
induction. D01 and D02 do not follow. There is no transfer to
Wilson–Majorana or the native actions.

Independent scope reviewer /root/doubling_scope_review.
The reviewer and author each ran the [checker](check_overlap_doubling_dec22.py)
using Python 3.13.2 and SymPy 1.14.0 from this directory.

```sh
python3 -I -B check_overlap_doubling_dec22.py
```

Both runs gave **PASS 15296 checks**. These check finite
identities, power comparisons and examples. The analytic
bounds come from the six proofs. The next missing estimate
is a bound independent of the fine cutoff for the integral of
the original fixed-resolution top coefficient divided by $Z_0$,
including the saturated sectors. No credit is requested.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
