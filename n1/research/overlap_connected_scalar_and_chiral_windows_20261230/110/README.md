# The same-period chiral test for the terminal logarithm

There is an obstruction to a proposed strengthening of U03. For the original four-antiperiodic (4AP) vacuum, a period-independent rooted absolute bound for **either** the fourth or sixth separated chiral source derivative of the integrated terminal logarithm would force the chiral two-point constant $\xi$ to vanish. This implication uses the common-schedule and sector-square inputs stated in [the proof](PROOF.md). It does not require a nonvanishing theorem. Given the additional nonzero-$\xi$ input of Application (2), the proposed strengthening fails. The fifth derivative in this test is exactly zero.

The positive estimate is a spatially weighted bound for the **extracted scalar** of orders four through six, uniform in the period and depth. The sum permits five independent spatial translations on the same torus and keeps an exponential distance weight. It also bounds the change of starting level. This locates the obstruction in the remaining integrated factor.

For $\xi\ne0$, a single separated bilinear in the numerator selects a chiral sign in the ordered limits with exactly the original denominator at finite regulators. Its connected responses tend to zero in every summably weighted spatial norm on the cell grid. The unweighted version needs spatial tightness. The insertion is a linear experiment and carries no assertion of positivity or of uniqueness of the vacuum within one sign.

[Source audit](AUDIT.md) and [pinned references](SOURCES.tsv) give the analytic assumptions for this experiment.

## Lean

Import `XuGap.Sprint110Terminal` to load all seven modules in namespace `XuGap.Sprint110`.

| Module | Result |
| --- | --- |
| [RootedJet](../XuGap/Sprint110RootedJet.lean) | Inversion on actual subsets, binomial calculation through degree six |
| [SamePeriod](../XuGap/Sprint110SamePeriod.lean) | Finite perturbation bounds for the global and sign-selected tables |
| [ScalarShell](../XuGap/Sprint110ScalarShell.lean) | Spatially weighted shell estimate and absolute summation |
| [OrderedLimit](../XuGap/Sprint110OrderedLimit.lean) | Iterated convergence, finite charge cancellation, signed lower bound after extraction |
| [Exchange](../XuGap/Sprint110Exchange.lean) | Exact tightness criterion and dominated exchange over moving windows |
| [ChiralWindow](../XuGap/Sprint110ChiralWindow.lean) | Sector integral, unbounded fixed windows and spectator product rule |
| [Terminal](../XuGap/Sprint110Terminal.lean) | Spatial packing, scalar summation and the combined theorem `terminal_obstruction` |

The Lean proofs start at the mixed moment tables, local shell data and continuum sector inputs. The identification with the published analytic estimates is in English. Constructing those estimates from the microscopic regulator in Lean, proving the sector inputs there and establishing unweighted tightness for a selected sign remain open here. The test concerns commuting source derivatives. It does not identify these derivatives with left link derivatives or assert a result for arbitrary marked fields. No assessment change is proposed.
