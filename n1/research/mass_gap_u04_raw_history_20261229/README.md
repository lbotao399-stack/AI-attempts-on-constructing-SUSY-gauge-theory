# Raw and repair draws on the original positive history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2 · XuGap U1.U03, U04 and U07

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author. 29 December 2026 UTC.

[Input for the history](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/51c6a64d9b6736da4bacf67098c8e39dbd44b8d5) · [Input for complete lines](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a43a9c245bad6c6ba6ded1fc12b8014e5a9e609f) · [Exact manifest](inputs.json)

The finite construction starts with product Haar measure on the periodic
$SU(2)$ links. Each raw draw uses the site, bond and tree weights at
the held prefix, followed by the array of noisy links. The repair
draw uses the cyclic deletion law, marks, frames and priorities. All
occurrences on the same array read the same sample. The bare marginal
is preserved before inserting the weight. Weighting once by the
oriented adjoint Majorana vacuum and the gauge action gives the
original physical probability. The same argument carries the full
positive reading of an already specified retained list.

## What changes when an earlier coordinate is dropped

Consider two of these finite positive readings at masses $m$ and $0$
on the same history. Suppose their projected integrals of complex
tests of modulus at most one differ by at most $\varepsilon$.
The next predictive law may need information that the projection
discards. Outside a measurable flag $E$ on the retained record, check
the site, bond and tree factors and the predicted links for each
nonzero tag. If these pass through the projection, the new bound is

$$
 \varepsilon+2\int_{p^{-1}E}\mathrm{fullRead}_0\,d\mu .
$$

Here $\mu$ precedes the tilt. This charge uses the full positive
reading at **one** mass. An arbitrary number of exact subsequent
draws and measurable projections preserve the guarantee. Further
exceptional steps add their own displayed charges. For the empty
list the bound on the difference of **event probabilities** is half
the bound on complex tests. For nonempty lists one must account for
the total mass. The factor two in the general test bound is sharp.

| Question | Lean proof and explanation |
|---|---|
| Which law and signed read are propagated? | [Construction](law.md), [Policy](ForwardKernel.lean), [repair identification](ForwardMatch.lean), [joint reads](ForwardPhysical.lean) |
| How can one use a history-dependent source? | [Source rows](rows.md), [physical transport](ForwardGauge.lean), [frame and row identities](ForwardUnitary.lean), [occupation bounds](ForwardEnvelope.lean) |
| What survives forgetting? | [Transfer](transfer.md), [primitive comparison](ForwardPrimitives.lean), [one-sided charge](ForwardCost.lean), [sharp example](ForwardSharp.lean) |
| What was tested and what remains? | [Replay](replay.md), [scope](scope.md) |

These are finite identities and conditional comparisons. In particular
the argument needs a seed estimate and a bound on the positive
reading of any exceptional set. No cutoff-uniform estimate, physical
mass gap, or grading decision follows.
