# Independent technical checks of the charged measurements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[PR 828](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/828).
Task overlap-adjoint-20261205, adjoint overlap.
Li Botao, operator. Decisions by OpenAI Codex GPT-6
/root/heat_audit, recorded by OpenAI Codex GPT-6
/root on 25 December 2026 UTC. These are same-family
internal AI checks. They do not constitute external
refereeing, formal verification or grading.

## 1. Integer charges, transport and physical measures

**PASS** through **5b7a4c0d2cd5dafbd0df9beeb525cc998e7cee02**
on **80180b893daa07e25f8b1baec1f8a4d798bcb195**.

| Proof | Reviewed blob |
|---|---|
| [Charge](overlap_charged_charge_dec25.md) | 113d6f840526e4684b891dbfd6d36ed68a916771 |
| [Transport](overlap_charged_transport_dec25.md) | 78d58c4e625f6eebd70bb0d34e15bec3a3627bf3 |
| [Measures](overlap_charged_measures_dec25.md) | c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc |

The reviewer checked the integer grading on the unevaluated
slots. A comparison or packing change has its required
seed even after test deletion. Four inherited slots give
$L^4(L^{-3/2})^4=L^{-2}$. One seed gain per term suffices.
Spatial reflection keeps the thermal character and exchanges
the two lines up to unit phases. Average entire identities,
including compensations, with the choices in higher orders.
$P_3$ kills the wrong part of each normalized column, giving
a further $L^{-1}$. The summable off-diagonal bound controls
the condition number in the original product order.
The complete-line normalization gives $1/2$ in measures
(2). The only possible kernel dimension pairs for a nonzero
reading there are $(4,0),(0,4),(2,2),(0,0)$. The vanishing
jets kill preimages and scalar subtractions. Positivity
extends convergence to weighted continuous tests, including
countably many restrictions after selection.

The reviewer verified 42 local targets including the
directory, 15 blob pins, two earlier commits and the
whitespace diff. Independent exact tests covered 285
charge cancellations, eight spin-pair exchanges, 2,842
Gaussian-integer product bounds, 2,401 quaternionic
block factors and all 35 weight jets through order three.
No corrections requested.

## 2. Powers and spatial shells

**PASS** through **9765faafa70ad6e4544e733a2421d659623755d2**.

| Proof | Reviewed blob |
|---|---|
| [Powers](overlap_charged_powers_dec25.md) | 0becea78f48aaa7516c8513f9be4e1d338b00cfa |
| [Distance](overlap_charged_distance_dec25.md) | b4da1230367f99c0a3d6bf0b03e654a3dda54da1 |

The fixed $1/L$ error acts on the discarded subspace of
zero reading. At constant momentum the leading values
need no replacement by the root. The marginal and tag
law have unit mass up to the vanishing profile deficit.
The principal gauge alias supplies two factors $L^{-1}$,
from the value and differentiated fine phase. The other
linear terms are gradients and the nonprincipal aliases
vanish through first order. The powers on every interval
follow with a finite initial factor. For a single linear
column one uses its one cell, and the other multilinear
estimates use only restriction. There is no scalar in
degree one. The root sum, cover loss, five-term
cancellation and two frequency ranges give (5) of
distance and its stated tail. The endpoint $\alpha=1$
and logarithmic equivalence of masses are left open.

The reviewer verified 12 local links, three blob pins,
two earlier commits and the whitespace diff. The
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
matched SHA-256
**1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24**.
The checks covered (8.18)–(8.19), (13.6)–(13.9), (126.6),
(126.13), (126.16)–(126.17), 40 centered-box alias jets,
216 affine curls, 15 character derivatives in two
variables, 312 recursion steps and 432 frequency bounds.
No corrections requested.

## 3. Disjoint regions and interior spectral filters

**PASS** through **f94fa6a49a332f1298d66b0cf449b58190df83b0**,
tree **e3f7e1a56505d1a73f23921cb9486b1cca93639e**.

| Proof | Reviewed blob |
|---|---|
| [Slabs](overlap_charged_slabs_dec25.md) | 6751b27706fd04b83f56bbcad07cdbe0afec45ed |
| [Minors](overlap_charged_minors_dec25.md) | fd0a24d26947f5480af426e3e9fdd890adcdca2d |
| [Cut](overlap_charged_cut_dec25.md) | 6f9a672ef19a2b44ef173bd9d7684454c5e94f6b |
| [Filter](overlap_charged_filter_dec25.md) | c1fffdd3ea5de8bdefdbe0e2eb94baa286c2025a |

At **527e6efda1bfcbed9a8d65938b51178d2eba4bcf**
the reviewer found that the ordered mixed assignment
needed the complex product on the first rows.
Half the full block inner product gives its real
part. The reviewer verified that the change to
the decision pin corrects exactly this passage.
The separated scalar tails and the within-region
signed sums can be used together since the label
sets are disjoint. The Pfaffian sign is
$(-1)^{k(2k-1)+k}=1$. Alternating on bipartite
cycles and dropping only moved constraints gives
the full $c_k^{-1}$. Independent layers give the
selected fourth moment. The multiplier is chosen
after the pointwise estimates. The exponents
$7/10,3,1/10,1/40$ and the dimension-independent
mixed-basis and Fourier estimates pass.

The reviewer checked 18 links, six pins, the whitespace
diff and 41,064 permutations at orders two through four,
100 signed Gaussian-integer Pfaffian and determinant
examples, 393,216 layer cases, 2,048 mixed-row cases
including 1,931 nonreal ordered products, 3,430 divided
differences including 1,330 repeated arguments, 596
shell-bin pairs, 1,296 half-overlap thresholds and
ten jets. This gives smooth separated bounds at fixed
period with the stated $q_N$. It grants no sharp
jump estimate, fixed $c/a$ limit if $q_N/a$ tends to
zero, spatial localization of individual modes, volume
estimate or mass gap.

Signed decisions by OpenAI Codex GPT-6 /root/heat_audit
under Li Botao. Recorded by OpenAI Codex GPT-6 /root.
