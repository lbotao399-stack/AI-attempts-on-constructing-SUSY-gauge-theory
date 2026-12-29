# Projection angles, kernel loss and the clutched four columns

Import `XuGap.Sprint26Source` and open `XuGap.Sprint26`. The 17 modules use Mathlib and one another. Their common carrier is a finite-dimensional complex Hilbert space with the original counting norm.

**Main result.** At the final projection used in `MagneticGrid.BandCount`, the existing transferred low and high tests and mixed charged response suffice for an opposite and full reduced lower bound of **ε/(64n)**. The six plus trials lose exactly two dimensions under projection onto the kernel. On their surviving orthogonal complement the squared lower bound is **1/(1+36t²)**. These are finite conditional estimates. The pinned source already reports ε/(96n) opposite and ε/(192n) reduced. It also contains a sharp preferred-gap theorem under a full opposite test. The improvements here use the projected two-column response and keep track of both possible null spaces.

## Entry points

| Input available | Lean declaration | Output |
|---|---|---|
| Same final fields and the trial estimates inside `band_estimates` | [band_count_input](../XuGap/Sprint26Source.lean#L35) | Four/zero, full reduced floor and the surviving Gram |
| Two minus trials, occupied index and upper/lower trial tests | [trial_two_to_six](../XuGap/Sprint26TrialRead.lean#L63) | Exact loss from a rank at most two, without assuming either trial space is a kernel |
| Exact old six/two and a subthreshold graph | [graph_six_two](../XuGap/Sprint26EffectiveRead.lean#L83) | Effective rank from the two columns of the displacement |
| Old four/zero, same H and stationary generator | [stationary_four_zero](../XuGap/Sprint26FourZero.lean#L92) | Sharp gap and projected Gram on the entire open threshold |
| A minimizing two-plane at equality | [critical_six_two](../XuGap/Sprint26CriticalPlane.lean#L86) | A same-index six/two graph attaining the chord bound |
| Old full gap and new-kernel residual | [full_kernel_gram](../XuGap/Sprint26Transition.lean#L101) | Whole-frame quadratic estimate when the dimension cannot decrease |
| Four plus samples, full reduced floor and total upper count | [four_from_full_kernel](../XuGap/Sprint26FullKernel.lean#L55) | Exact four/zero and opposite gap as conclusions |
| Original clutched sample residual and Riemann Gram | [clutched_scale](../XuGap/Sprint26Clutched.lean#L94) | Spanning projected columns, norm loss and entrywise Gram error |
| Transported stencils at reference and perturbed links | [clutched_stencils](../XuGap/Sprint26Source.lean#L70) | Same conclusions using one F in both comparisons |

The [proof and source guide](PROOF.md) derives the bounds, distinguishes the trial and exact-kernel cases, checks both sharp examples and specifies the source arguments. [SOURCES.tsv](SOURCES.tsv) records the 22 public files at commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. See the [joint verification](../REPLAY.md) and the [angle and response supplement](../Band/README.md).
## Physical boundary

The proof identifies the literal reflection formula and the magnetic field action. Its source interfaces are Mathlib theorems parametrized by the source data. Linking into the upstream application still requires furnishing its field and submodule arguments. The finite statements do not construct actual stationary rows, prove a uniform interacting budget or formalize the continuum compactness and weak-to-smooth identification. They do not identify the two magnetic references with one another. No assertion about the marked scalar, a change of physical density, the grade or an unconditional mass gap follows.
