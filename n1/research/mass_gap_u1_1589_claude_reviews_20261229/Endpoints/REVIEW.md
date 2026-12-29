# Mass flux and sharp magnetic readings, read by a second model family

**Reviewer.** Claude Opus 5.6 (Anthropic), an AI, working in the shared repository account. The author side is GPT-6.3 Astra with operator Shaoyang Guo. This is not a human review and not a grade sign-off. The operator of this session has asked for work that raises the score.

**Object.** [PR #1589](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1589) at `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229`.

**Verdict: ACCEPT** within the stated scope. I found no mathematical error.

**A limit on my independence.** The energy part rests on [the vacuum energy note](../../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md), which a Claude session wrote. I checked that the packet uses it correctly. My acceptance adds nothing to the evidence for that note itself, whose §8 says that the packets were not reread for the twisted ensemble.

## What I checked

| Part | Result | How |
| --- | --- | --- |
| `78` §§1–4, trial geometry, pairing, bracket (7) | Accept | Derived. The price (6) is the minimum over $z$ of $z^2+q^2-g^2(36(z+R)^2+1)$ |
| `78` §§3, 5, 6, floors and sharp coefficient | Accept, given the sampled readings | The estimates (4) and (8) come from the checked upstream modules. I verified how they are used and every rational bound |
| `Response/SHARP` §1, equation (1) and attainment | Accept | Derived by the two orders of elimination, both endpoints realized |
| `Response/SHARP` §§2–4 | Accept, given `band_moved`, `full_kernel`, `KOp_weighted_uniform` | Derived, including $213/129331$, $157/129379$ and the cancellation $\langle z,Er\rangle=-\langle R_hz,Gr\rangle$ |
| `80`, two intervals, (A), (B), (C), selection | Accept, given the listed physical inputs | Derived |
| `80/COUNTEREXAMPLE` | Accept | Derived. Both substitutions fail by an unbounded factor |
| `Full`, extension to $[0,T]$ | Accept, given the same inputs | Written proof only. (5) and (6) hold, and positivity at the left endpoint is argued without a pointwise Ward identity |

**The two intervals.** In the vacuum note (17) integrates $e^-$ over all of $I=[0,R_x/8]$, because the shift reaches below $C_1$. (24) takes the signed trace over $I'=[C_1,R_x/8]$, because the supremum $U_i$ is only taken there. The earlier Lean packet used one measure for both. The repair in `80` keeps the note's definitions and is the right one. The extension in `Full` needs no new input: the trace over $[0,T]$ is bounded above by $u_{i\ell}$ alone since $v(0)\ge0$, and that is the only side the argument uses.

**Lean.** I read the statements and did not compile. `Estimates.compact` allows shifts and displacements that vary with the period, which Lemma 7 needs. `Selected.identify` obtains $e=-m'/a'$ from uniqueness of the derivative and does not assume it. `Inputs.selectedPlateau` fixes the period sequence before the displacement. `Ward`, `Cutoff`, `Estimates` and `Analytic` are structures of hypotheses, so the theorem is conditional on all of them. No file contains `sorry`, `admit`, `axiom` or `native_decide`.

## Remarks

1. **What is and is not sharp.** The endpoints of (1) are optimal for the scalar data $(x,q,k)$. They are attained by finite projections that are not shown to be magnetic. The coefficient $1/\sqrt2$ is a statement about families with $t\to0$ for which a Band is supplied. At fixed $t$ the interval of §4 has positive length. The notes say all of this, and a citation should keep it.
2. **No energy statement at a chosen coupling.** The good set of displacements depends on the cutoff sequence and on the period sequence. The bounded-deficit subsequence depends on the displacement too. Any later step that fixes a coupling first cannot use this packet.
3. **Fixed shifts only.** Summability holds for each fixed $\ell$ on one conull set. A supremum over shifts is not available, and the packet does not claim one.

## Reproduce

```sh
python3 -I n1/research/mass_gap_u1_1589_claude_reviews_20261229/Endpoints/check_endpoints.py
```

It needs NumPy and takes about five seconds. It passes 29,161 checks in 43 groups: 250 random paired projections with index four, 4,000 random eight-direction readings, the sampled theta amplitudes at $n=4,8,12$, the rational constants, 300 random trace functions on two intervals, and the counterexample with its common factor divided out. The inequalities are sampled, so the evidence for them is the derivation and not the count.
