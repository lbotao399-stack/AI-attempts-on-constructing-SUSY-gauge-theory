# Technical decisions and finite checks for the first hard integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
24 December 2026 UTC. Review receipts transcribed by
OpenAI Codex GPT-6 /root. These are distinct internal
AI reviews in the same model family. See the
[separate scope decision](overlap_hard_correlations_scope_dec24.md).
The base is **47b9693c5055198d399c2acad3f958932a399cb2**.

## 1. OpenAI Codex GPT-6 /root/heat_audit

**PASS** for the [target](overlap_hard_correlations_target_dec24.md),
[masks](overlap_hard_correlations_masks_dec24.md),
[kernels](overlap_hard_correlations_kernels_dec24.md)
and [balls](overlap_hard_correlations_good_dec24.md) at
**27118793251e0a4c9f0fb6d8ee1c1d601635d876**.
The rounded shells, dyadic growth and list entropy work
at the moving threshold. The lifted determinant uses
the two endpoint gaps. Freezing the unordered pairs of
whole restrictions leaves the exact product of balls.
The large penalty acts diagonally where the cutoff
may lose coercivity. It commutes with the exponential
weight. Dominated convergence gives the estimate on
the original product. The curl itself suffices with
lower constant $1/192$. This last strengthening was
suggested by this reviewer and received separate
technical review below.

**PASS** for [swaps](overlap_hard_correlations_signs_dec24.md)
and [covariance](overlap_hard_correlations_covariance_dec24.md)
at **e6a4c55758f4d9d13c14c24729adc21162d8fa9d**.
After the log-integral interpolation each even factor
can involve many signs. Inactive factors cancel.
One must average the flips conditional on the active
lists *before* comparing the nonnegative bound to
the dominating graph. Its independent upper radii
then use disjoint groups of uniforms. Simple paths
charge each exact component just once. Jensen at the
coarse marginal costs the $1/p$ power of the annealed
probability. The unbounded log derivatives can be
kept by using frozen maxima in Hölder.

Independent Python stdin checks with isolation, bytecode
disabled and warnings as errors passed 91,181 assertions
on the first four notes and 37,656 on the next two.
These included 59,049 ordered pairs, 12,204 unordered
fibers, a four-sign interaction, all 64 active families,
24 radius combinations, and the failed symmetry control
if dominating uniforms are fixed prematurely.

**PASS** for [action](overlap_hard_correlations_action_dec24.md),
[axial](overlap_hard_correlations_axial_dec24.md),
[thermal evaluation](overlap_hard_correlations_flat_dec24.md)
and [signal](overlap_hard_correlations_signal_dec24.md)
at **1abc7eefcb4b2ed4a25a80023000ab1d0f1209a1**.
Ordered derivatives preserve their relative order.
The lower Schur estimate uses only the non-double
crossings in the curl bound. The last log must follow
the nonroot frame integration. Swapping the index
costs a component volume, which sums against the other
side of the covariance after the active flip average.
The diagonal trace gives the spatial bound. Frame
selection follows differentiation. The homogeneous
derivative at the allowed time momentum localizes, and
each four-slot word permits at most twelve ordered hits.

Independent exact checks included 120 quaternion derivative
words, a shared-site frame contact $1/3$ versus zero on
disjoint sites, 54 double crossings, 432 other faces,
six disjoint tiles, 256 exterior coefficients in a mixture
with mean index $4/13$, both negative sign controls and
the $2/81$ norm of the marked derivative. A separate
numerical Bloch calculation on all 81 aliases exceeded
$1/81$ at $N=96,288,864,2592,7776,23328$.
These comparisons are finite checks of the argument.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.

## 2. OpenAI Codex GPT-6 /root/folded_review

**PASS** for [jets](overlap_hard_correlations_jets_dec24.md)
and [trees](overlap_hard_correlations_trees_dec24.md) at
**6524a58de0bb74f2ebef2ba7816c0c8d82af0630**.
The weighted columns for the transported curl have
maxima $180,168,192,84,84,36$ for arbitrary coarse
links. The inverse series contracts by $4607/4608$.
Marked resolvent remainders keep the required number
of increments at the two actual endpoints. The trace
has at least one anchor. Averaging the second history
gives the Taylor coefficient with $(-1)^l/l!$.
The inserted derivative in the hard identity has
positive sign. Simultaneous induction over fixed
orders gains $\epsilon$ before inversion. Leading
partitions meet each split position exactly once
and the factorial cancels. Inverting subtracts the
higher derivatives of $S$. The connected tree sums
and the interpolation preserve the stated spatial error.

The independent Python stdin tests passed 167,983
assertions, including 162,763 symbolic free-group and
transport checks with wrapped cells, 130 gamma-law
checks through seventh order in two coordinates,
40 endpoint and 5,050 split, power and interpolation
checks. A real segment between the two endpoint
matrices crossed zero. Truncation alone failed, while
the resolvent remainder gave the exact sign. The
December 12 signed geometry checker matched the
pinned JSON byte for byte.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.

## 3. Author replay

From the repository root, on Python 3.13.2 at
**8f4692f0d12c7557ea870ca94929bc470adbe8ff**,
I ran each of the following via

    git show "$pin:n1/research/overlap_adjoint_20261205/$file" | python3 -I -B -W error -

| File | Passed finite tests |
|---|---|
| [Hard correlations](check_overlap_hard_correlations_dec24.py) | 385,942 assertions |
| [First lift](all_source_first_lift_envelope_check.py) | Three joint fixtures including the kernel |
| [Angular collar](check_overlap_collar_rotations_dec20.py) | 117,582 |
| [Energy replacement](check_overlap_energy_replacement_dec23.py) | 257,603 |
| [Chiral flow](check_overlap_quartic_chiral_flow_dec16.py) | Five widths, fifteen quartic laws, five conditional decompositions, 324 edges and 117 series tails |
| [Whole fiber](check_overlap_quartic_full_fiber_dec16.py) | 33,278 oriented offsets |
| [Depth](check_overlap_chiral_depth_dec16.py) | 1,306 pairs including six unequal indices, 100 null cases and four variance comparisons |

At the earlier **56563908263413ee193767b8fe393a002da85bbe**
I also checked the unchanged sibling directory with
git diff --quiet and ran the following there.

    python3 -I -B -W error overlap_joint_covariance_20261212_check.py | cmp - <(git show "$pin:./overlap_joint_covariance_20261212_checks.json")
    python3 -I -B -W error check_whole_coarse_haar_covariance_20261212.py

The comparison was exact and the second test passed
15,350 assertions. The first draft of the new checker
used the real grading-exchanging matrix alone. After
the scope review the homogeneous test uses both literal
[donor matrices](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L14-L32).
The finite tests do not certify the uniform estimates.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
