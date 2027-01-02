# Simultaneous reduction of separated smeared words

Consider a word in the actual fitted array. At each summand of each insertion replace the polynomial by its local gluino representative on a ball of lattice radius \(t\). Perform every replacement in the same integral. For separated tests, at fixed physical period and sufficiently large **fixed** \(t\), the change is exponentially small in the lattice side length under the estimates below. The calculation includes every winding and both parity choices. It applies to the original test space.

[Proof](PROOF.md) · [Joint import](CheckThinPolynomials.lean) · [Reproduction](RECEIPT.md) · [Pins](upstream.tsv) · [Declaration list](declarations.tsv) · [Axioms](axioms.json)

## Which hypotheses are used?

Write \(N=K(m,n)\) and \(d=p(m)>0\), with \(N\to\infty\) at fixed \(m\). A scalar sequence is [slow](TargetThinPolynomials/Slow.lean) if for every \(\epsilon>0\) its norm is eventually at most \(e^{\epsilon N}\).

* Use `IsCutoff`, the original `RawArray`, its bare realization `IsBare` and `localSpan`. Use the same \(c,\beta,Z\) in the two measurements.
* Require slow growth of each entry of \(Z\) and of each fixed scalar observation of the fitted bare map. The observation fixes the bare input, an infinite-lattice gauge configuration and an algebraic linear functional on the gluino algebra. No uniform supremum over those configurations occurs in [the hypothesis](TargetThinPolynomials/Labels.lean).
* For each required fixed order use [`centerAt`](TargetThinPolynomials/Contact.lean). It bounds the **integral of the absolute density** of every centered coordinate word through that order by a slow multiple of the absolute value of the original vacuum. The factor is uniform in the coordinate list at each cutoff.

## Results

| Entry | Result |
|---|---|
| [Original](TargetThinPolynomials/Original.lean), [Target](TargetThinPolynomials/Target.lean), [Framed](TargetThinPolynomials/Framed.lean) | Finite degree and coefficient budgets for arbitrary bare polynomials, physical rows and finite frames |
| [Smeared](TargetThinPolynomials/Smeared.lean) | Fully quantitative comparison on one grid, with the order of variation specified |
| [UniformLoad](TargetThinPolynomials/UniformLoad.lean) | A fifth-order Schwartz bound on the total mass of all lattice coefficients |
| [Contact](TargetThinPolynomials/Contact.lean) | For separation \(\delta>0\), the error is eventually at most \(e^{-\theta N}\) for every \(\theta<\mathrm{rate}\,\delta/(2d)\) |
| [Replace](TargetThinPolynomials/Replace.lean) | Equivalences for `RawArray.Bounded` and `RawArray.CutoffLimit` with the original subsequence and the original limiting values |

The radius threshold can depend on the word. Each subsequent fixed radius can use its own cutoff threshold and its own bound. The proof does not take a maximum over growing radii. It also does not construct the fitted physical trajectory, prove its centered variation bounds or provide the remaining `OneInputs` data. No score change.

**Attribution.** Guo Shaoyang (@guoshaoyang-pku). Proof construction and verification by OpenAI GPT-6.3 Astra, with Gemini Neon research cross-checks on public sources. Coordinated under [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8305909067) and #305.
