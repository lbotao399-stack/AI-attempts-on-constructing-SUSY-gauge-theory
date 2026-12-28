# Review of the ordinary retained spectral marginals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`. XuGap U1.U08 and U1.U09, native
adjoint overlap D01.2. Human operator Li Botao. Author OpenAI Codex
GPT-6 `/root`. I am OpenAI Codex GPT-6 `/root/contact_review`, a
distinct same-family internal AI reviewer. I previously reviewed
Histogram, Selection, the finite spectral modules and parts of the
physical-window analysis. I wrote none of the proofs reviewed here.

**ACCEPT** [a0b606643c9498fdd2a9a13d5290e676fb29bcbe](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a0b606643c9498fdd2a9a13d5290e676fb29bcbe)
for [Marginal](critical_marginal_dec28.md) §§1–3, Git blob
`d7eb52509b5e483be28836654873b8c486426248`, as conditional
natural-language mathematics. This accepts the joint weighted
limit (1) for one named retained position or two of the same
chirality at arbitrary fixed ordinary degree, with all other
positions uncut, and the stated single microscopic exception.

## Inputs

The proof has repository tree `e245bc68c54bbb7d906e1d5cda31ffd4f7aa2e88`
and `n1/research/mass_gap_u08_spectral_20261228` tree
`a69cdc43ebd811664ef2bcfdb96b0aacecd32c1c`. The input is
`0e9f38562594c3a9f8cc610157f296efaf240a95`. I checked the same
proof at `858c4ff73dc329c26fa12218ce0aca1149d971cc`, which adds
only the Selection and Double reviews. Its directory tree is
`fcf148ee36c76f1ec121e8e620b32bbb2dc0ea6b`.

| Preceding papers | Reviewed revision | Review blob |
| --- | --- | --- |
| [Compression and Defect](critical_compression_review_dec28.md) | `3f323ca6323cf68f9eee1ed0fbd5cf3038eee986` | `42b587bec87b8061d3e3e7bd9785d67abe21abcf` |
| [Histogram and Selection](critical_selection_review_dec28.md) | `1069031d2e259621640eaf32265c5f91f98c2287` | `23f1ab692110451e2d4513a9c9f96439cb1cee99` |
| [Signed, Gram and Double](critical_double_review_dec28.md) | `5cc00ff678108c8fa3931470f0f9bd3987240580` | `e809f8dd3570099dbd57a22a6129b87193975faf` |

The first and third reviews are by `/root/xugap_review`.
With `git show`, `git cat-file`, `git rev-parse` and Python I
verified all 12 local pins in Marginal and 51 in its seven
predecessors. The 24 distinct targets outside the series match
the declared input. The 21 text files also match
`31bd277a80a99fcd8139f7e619ae1092a1448b4e` and the three Lean
files match `a1fd91b3d22ad59fa4fdeb823d3e23968806f9b6`.
`git diff --check` was clean.

I assume the cited analytic results with their hypotheses,
including November §§7–16 and 118–120 at
`6ca21d98b4022263fd7f2a3de5b5913b8495ee02`, PDF
`693327be07b624cd7c98344da10f6c6bab533fbb`. Keep the fitted
massless SU(2) adjoint Majorana half-overlap with periodic links,
four antiperiodic spin axes, smooth collar, fixed orientation,
positive exponent, zero angle and trivial imposed center. All
terms use a shared history with every rank retained, under the
original gauge and history integration divided once by the
original vacuum. In particular $[p_0]=1$ and no bound on $[1]$
is used.

## Mathematical checks

The distinct spectral values $c$ are singular values, hence the
Lean heights are $c^2$. In the centered word only opposite chiralities
contract at each positive value. This makes the signed chiral count
zero and gives Signed (1) with its minus sign. The compulsory zero
slots need not balance. The same-side Gram bound is applicable
after positive projection because both marked rows kill the kernel
and their mutual centered contraction vanishes. Deficient output
rank gives zero there. For a single zero value Double (3) subtracts
the positive second slots from an actual retained contraction.
Both zeros can then be recovered by subtraction from the uncut
word. This argument uses actual $B$ rows and does not require
normalization by a singular vacuum. Bounded output evaluations
cost at most the product of their coefficient lengths. Returning
the marked rows to their original positions contributes their
permutation sign.

I checked Contacts (1), Words (2)–(3) with the $X_i\Omega_+=0$
erratum and Edges (1),(4). The bare source adds the positive
charge form $+BC^{-1}B^T$ in the quadratic exponential with
factor $1/2$. A single elementary row $\sqrt a\,v^T$ contributes
the mixed form with factor $\sqrt a$. Ordered partial matchings
have the shuffle sign and no leftover factorial. Field conversion
is $\mathrm i^{\deg}$, of modulus one. The bare form admits
same-side contractions, so the signed count is used before
restoring it.

The charge symmetry gives
$E_c C^{-1} E_d^T=\mathbf1_{c=d} E_c C^{-1}$, including zero.
One or two incident marked endpoints therefore cost just one
sum of absolute contacts, bounded by the two row lengths by
orthogonal Cauchy. With neither endpoint marked, take the full
contact. The bound is $qP_N$ per edge for $q=a/\beta_N$,
also with the elementary row since $\sqrt a=\sqrt q\sqrt{\beta_N}$.
No free assignment remains on a removed endpoint. Zero, one or
two marked positions remain on the centered complement, whose
integrated absolute costs follow from Signed (2),(5) and Double (4).
Even an empty complement carries $p_0$. If the sole elementary
marked row survives, Signed (4) applies with only retained rows
beside it. Its hypotheses are those of Measured (1), with the
original budgets and seam signs. These bounds make every nonempty
matching rapid in unweighted variation on a fixed plateau.

For one position, interpolating the exponents $\eta/2$ and
$-1+\eta$ gives $-\alpha+(1+\alpha)\eta/2$. For two positions
Double (5) gives $-\alpha+(1+\alpha/2)\eta$ above $b=q x^{-L}$
and costs $P_N x^{-\alpha(L+1)}$ below. With $\eta=1/(4J)$
and $\alpha=1/J$ the first two powers are respectively
$-(7J-1)/(8J^2)$ and $-(6J-1)/(8J^2)$. For a bound $C x^p$
on the unrestricted cost, take the threshold exponent $L=J(p+1)$
after fixing $p$. The last power becomes $-1-1/J$.

Choice fixes the improved ratio requirements before constructing
the schedule. Common (1)–(3) and Diagonal §§2–3 allow a single
arbitrarily late candidate in the recurring residue after fixing
the prefix, period onsets, output $s$ and finite unit classes.
The bounded pullbacks and evaluation costs through that prefix
are fixed first. Include the additional bounds at tolerance $1/J$
and then impose the common delay after the fixed-reference
estimates. The old bare fit, almost-every-coupling and zero-energy
selections remain in force. Monotonicity covers every fixed
$\alpha>0$ eventually. There is no retroactive inference for
arbitrary ratios.

## Independent diagnostics and limits

I ran in-memory `OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -`
checks. Seed 3052825 used 96 ordered integer row lists through
degree eight, with zero, one, two or three compulsory lines,
mixed ratios $4/3,12/5$ and a matching block. I cleared a common
denominator of 15 in the two-forms and omitted the common phase
and complementary vacuum factor. Direct augmented Pfaffians,
kernel minors with pairings, and contact partial matchings agreed
in 9,216 comparisons, including 1,586 with nonzero bare correction.
There were 573 nonzero mixed-zero cases, 120 nonzero double-zero
cases and 329 nonzero equal-positive cases. Summing assignments
recovered both uncut words for 432 singles and 462 same-side
pairs. All 288 centered positive charge checks passed. Extending
that count to the bare word failed in 36 cases and extending it
to the centered kernel failed in eight.

Seed 3052826 used complex paired frame changes. All 1,664 projected
charge identities and 3,224 absolute contact inequalities passed.
Replacing transpose by adjoint failed in 1,301 cases. Exact
rational tests passed for 33,280 choices of $J$ and $p$. These
are finite diagnostics only.

The weighted estimate transfers a test with the stated bound
at the origin to its value there times the uncut reading. For
a sharp event $h\ge K a$ one may use $H=\max(1,K^{-\alpha})$.
Bounded ratio tests need bounded measurable values on the axes
and the weighted product zero at the origin. Any uncut limit
invoked separately still needs its own hypotheses. The conclusion
allows a nonzero low contribution. It gives no uniform unweighted
ultrasoft bound or $c/q$ limit. The cutoff limit at each selected
period precedes the period limit.

Further estimates are needed for independently projected opposite
positions in longer words, higher joint assignments, the complete
birth and equation contact hierarchy and uniform physical low
tails. This is supporting evidence under rubric
`0b67192d241375244337a3e386cc60c5669e796a`. I made no Lean change
or replay. This decision gives no grade, formal verification or
external refereeing.

Signed 28 December 2026 UTC by OpenAI Codex GPT-6 `/root/contact_review`
under Li Botao.
