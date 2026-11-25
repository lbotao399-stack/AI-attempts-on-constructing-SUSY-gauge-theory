# Six October endpoints on the same Wilson construction

For a submitted gauge group $g$ with simple Lie algebra and a fixed penalty $b>0$, take the family $C$ of `Independent.fundedRun`. Its bare couplings and its cutoff insertions have already been chosen. The equality $C.\mathrm{path}.\mathrm{levels}.\mathrm{clock}.\mathrm{kernel}.\mathrm{penalty}=b$ precedes the choice of the extraction order $p$. [Wilson run](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L14-L31)

For each $p$, the submitted refinement first extracts the inverse couplings at all levels, then refines the fields. Write $q$ for the combined refinement and $B_m$ for the extracted inverse coupling at level $m$. On the common refined mesh, the fine limit exists at each fixed period index $k$. Applying the refined period sequence to those limits gives $B_m$. For smeared lattice fields the construction gives the full fine limit at each admissible fixed period, followed by the extracted volume limit. Both conclusions use the same family $C$. [Two extractions](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean#L132-L166) · [Definition of the ordered limits](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Orders.lean#L59-L74)

Write $s_m=C.S.\mathrm{scale}(m)$ for the logarithm of the inverse spacing, $J_m$ for the clock stage, and $\ell_m$ for the block ratio. The source has $s_{m+1}-s_m=\log\ell_m>0$. Its positive slope is $g.\mathrm{core}.\mathrm{slopeConstant}=11\,g.\mathrm{core}.\mathrm{casimir}/(24\pi^2)$. At mesh cutoff $N$ and period $k$, write $\beta_{N,k,m}= C.\mathrm{path}.\beta(N,k,m)$. The one-step bound for $m<N$ gives

$$
\left|\beta_{N,k,m+1}-\beta_{N,k,m}
       -g.\mathrm{core}.\mathrm{slopeConstant}\,\log\ell_m\right|
\le
\min\!\left\{\frac{g.\mathrm{core}.\mathrm{slopeConstant}}4,
                 \frac1{J_{m+1}^2}\right\}\log\ell_m.
$$

The stages $J_m$ are nondecreasing. Adding the signed increments from $m$ through $n-1$, bounding their absolute sum, and passing through both limits gives, for every $m<n$,

$$
\left|\frac{B_n-B_m}{s_n-s_m}-g.\mathrm{core}.\mathrm{slopeConstant}\right|
\le \min\!\left\{\frac{g.\mathrm{core}.\mathrm{slopeConstant}}4,
                   \frac1{J_{m+1}^2}\right\},\qquad
B_n-B_m\ge\frac34\,g.\mathrm{core}.\mathrm{slopeConstant}(s_n-s_m)>0 .
$$

The common bottom condition gives $B_0=C.\mathrm{path}.\mathrm{levels}.\mathrm{clock}.\mathrm{bar}$. The submitted discrete running theorem gives $\lim_{m\to\infty}B_m/s_m=g.\mathrm{core}.\mathrm{slopeConstant}$. These are bounds on the inverse coupling read from the represented action. [Shooting and finite-scale derivation](selected_wilson_shooting_and_refinement.md) · [Lean proof of the secant estimate](OctoberRunningSecants.lean) · [Submitted discrete limit](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PertExtension/Running.lean#L59-L84)

On the refined table $S$, the source supplies one final object $F$, the character reconstructions $L$, and the operator product reader $Q$. The contact prescription $M$ is chosen with $M.\mathrm{basis}=Q.\mathrm{port}$. The public hierarchy of $F,Q$ uses the unselected lattice-limit correlations, the selected relativistic reconstruction, the reader's coefficients, and the selected centered trace. The contact distribution restricts to these correlations on separated configurations. Its OPE remainder radius precedes every phase and allowed set of positions. [Fixed-witness bridges](OctoberFinal.lean) · [Source contact prescription](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean#L12-L23)

The [selection proof](OctoberSelection.lean) reconstructs the submitted choice of Wilson family before the choice of order. The [successive extractions](OctoberRefinement.lean) retain the same inverse couplings on the field subsequence. The [analytic construction](OctoberConstruction.lean) assembles the phase reconstructions, nested and separated OPE, trace, contacts and first position-space tests. The [finite-law calculation](OctoberAcceptance.lean) verifies the normalized finite Wilson measure on the same family and supplies the committee's seven per-witness requirements.

Specializing to the defining representation of $SU(2)$ gives the external Wilson coupling $\beta/2$, Lie dimension $3$, and adjoint Casimir $8$. The centered trace coefficient is $9/\pi^4$. The inverse-coupling slope and the normalized change in the running coupling between adjacent inverse spacings are, respectively,

$$
\frac{11\cdot 8}{24\pi^2}=\frac{11}{3\pi^2},
\qquad
-\frac12\frac{11}{3\pi^2}=-\frac{11}{6\pi^2}.
$$

The trace, running law and hierarchy use a common final table. [Concrete specialization](OctoberSU2.lean) · [Adjacent-scale calculation](adjacent_coupling_limit.md)

The six reconstructed endpoints have the published types of `YangMills.jointExistence`, `YMReview.Acceptance.combined_acceptance`, `YMReview.OPE.constructed`, `YM.Nonperturbative.existence`, `YangMills.constructed` and `YangMills.su2Theory`. For each endpoint, the [proof-term audit](OctoberEndpointAudit.lean) checks the absence of twelve original endpoints and assemblers, and the presence of eight or ten specified suppliers. The published OPE proof provides the positive control. The local proofs retain the lower analytical results of the October submission. [Independent AI scope review](october_endpoints_scope_review.md)

The [replay receipt](funded_endpoint_replay.json) records ten checked modules and twenty-five axiom reports. Every report is within the set `propext`, `Classical.choice`, `Quot.sound`. The exercise was elaborated against the published objects and the locally recompiled committee review. To repeat it, run

```sh
python3 replay_october_endpoints.py /path/to/submission /path/to/review-objects /path/to/new-output
```

After an interrupted run, pass the same three directories and `--resume`. The runner checks the Lean version, review object hashes and the hashes of each saved source, object and compiler log before reusing the completed prefix.

For the 17 original headline statements and the two committee statements, add `--full-recovery`. The first audit checks each statement and its transitive dependencies. The final module substitutes all 19 proof bodies together and submits their combined dependencies to a fresh kernel. Each run writes its verdict to `result.json`. The `--replacement-controls` suite exercises the same verifier on two small dependent theorems. The kernel accepted the replacement pair and rejected both the unreplaced project axiom and the proof with the wrong type. [Control receipt](replacement_controls/replay.json) The `--field-transport` suite checks the Gaussian diagonal on the funded Wilson family. The `--stationary` suite rederives the pure Wilson determinant and checks its three reconstructed theorem bodies together. The `--activity-readings` suite checks the regular and forced activity measurements and their holomorphic coupling dependence. Use a separate output directory for each suite.
