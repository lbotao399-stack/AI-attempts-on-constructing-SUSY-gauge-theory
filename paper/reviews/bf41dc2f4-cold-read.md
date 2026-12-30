# Reading the article without the research notes

A separate GPT-6 reader received [the article](../main.tex), its included
[table](../status_table.tex) and the twenty [questions](../questions.json)
in order, with the answers removed. It had no conversation history,
research notes, Lean files or answer key. The text, table and questions
are those of [bf41dc2f4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c/paper).
This tests comprehension. It gives no mathematical review credit.

## Responses and grading

The table condenses the reader's answers before any correction. The fixed
key was applied afterwards. Items 10 and 15 lack one part of the key.
The result is **18/20**.

| Question | Answer recovered from the text | Location |
|---|---|---|
| 1 | SU(2), one massless adjoint Majorana gluino. | Lines 35–36 |
| 2 | Neither uniqueness of the limit nor a mass gap is claimed. | Line 84 |
| 3 | Spacing and bare coupling go to zero, period to infinity, along subsequences. First remove the cutoff at fixed period. | Lines 45–47, Steps 14–15 |
| 4 | An average over vacuum sectors. Almost every sector has a positive-energy Minkowski theory with a unique invariant vacuum, covariant local fields and unbroken supersymmetry. Interaction remains open. | Claimed theorem, Step 21 |
| 5 | The two chiral gluino bilinears and the products of field strength and gluino. | Lines 38–42 |
| 6 | The free bilinear has a nonzero connected two-point function. Require both failure of every pure power to give a nonzero scaling limit and failure of pair factorization for a four-point function of the fermionic products. | Lines 56–58, 75–79, Step 22 |
| 7 | Keep plaquettes close to one. A finite shift of the inverse coupling and terms above dimension four remain. Universality under removal of the cutoff is unproved. | Lines 111–116 |
| 8 | Overlap from the Hermitian Wilson operator of mass $-1$, antiperiodic on all four axes. | Lines 119–124 |
| 9 | The Pfaffian of $CD_m$ times a volume-dependent constant. | Lines 125–126 |
| 10 | **Incomplete.** Fix the orientation at mass one. The Pfaffian is positive for $0<m\le 1$ and nonnegative at zero. | Step 03 |
| 11 | The center is trivial on the adjoint and the bilinear is invariant. In the chiral SU(5) representation no fermion mass is center invariant. | Lines 98–102, Step 11 |
| 12 | Index divisible by four makes the measure phase one at angle $\pi/2$. Each mass term changes sign. | Steps 04, 11 |
| 13 | The decrease in $1/g^2$ is $6\log b/(8\pi^2)$ with an order-$g^2$ correction and a summable error. The two contributions give $22/3-4/3=6$. | Step 12 |
| 14 | Remove dimensions at most four. The remaining terms contract by at most a constant times $b^{-1/2}$ for sufficiently large block ratio $b$. | Step 08 |
| 15 | **Incomplete.** The text denies exact positivity at finite spacing. Its proposed lower bound tends to zero from below. It asserts exact positivity for the comparison integral and the limits. | Steps 05, 18 |
| 16 | Supersymmetry breaks at finite spacing. The exact identity contains breaking and contact terms. Finite current renormalization and mass exclusion enter restoration at separated points. Contact terms define the transformations. | Steps 24–27 |
| 17 | Matrix elements on the common domain converge. With fixed time smearing the growing surface contribution obstructs strong convergence. | Step 28 |
| 18 | Stress-tensor flux generates translations with unit coefficient. This fixes the magnitude, leaving the phase conventional. | Steps 23a, 26 |
| 19 | 01, 02, 03, 04, 06, 11, 24. Step 06 specifies ratio three. | Table 1, Step 06 |
| 20 | Written proofs are project notes written and reviewed by AI systems. No human expert has verified them. Step 22 remains open. | Lines 313–319 |

## Two omissions and three places to read closely

- **10.** Pointwise nonnegativity alone permits an identically zero
  integral. The [free field and its open neighborhood](../sources.md#why-the-denominator-is-nonzero)
  give strict positivity after fixing the orientation.
- **15.** The answer omitted the nonlocality in time cited in the key.
  The reader also flagged a problem with that reasoning. Neither
  nonlocality nor the proposed lower bound supplies a negative reflected
  form. [The cutoff calculation](../cutoff.md) distinguishes the pure
  gauge statement from the joint fermionic problem.
- **06.** Composition of the [ratio-three maps](../../formal/overlay/Paper/Step06.lean)
  does not identify those maps with the noisy large-ratio step in the article.
- **30a.** Lines 304–307 need the coefficient and errors in the derivative
  of the log partition-function ratio, and an argument for the choice
  of a subsequence at almost every coupling.

AI reading and grading, 30 December 2026. A fresh reader supplied the answers.
OpenAI Codex graded them under Li Botao's project rubric.
