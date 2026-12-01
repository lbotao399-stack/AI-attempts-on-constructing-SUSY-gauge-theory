# Public continuum input for four-dimensional N=1 SU(2) Yang–Mills

Checked 23 November 2026. This note audits statements and definitions in public sources; it does not claim to have rebuilt or independently checked the million-line Lean proof.

## The subsequent public release

The 26 October OpenAI announcement deferred release of the physics artifacts. There is a subsequent release: the Yang–Mills group provides the original 28 October submission and its 10 November assessment. Its current organization page says the QCD and chiral SU(5) links will be added when their materials are released. The public organization currently lists only the pure-Yang–Mills archive, the pure-Yang–Mills results repository, and its organization metadata repository. The 4 November submission in the results table is another entry in the **pure-Yang–Mills** category, with assessment in progress; the table does not make it a fermion theorem.

Primary sources:

- https://openai.com/index/building-scientific-understanding-with-academic-communities/
- https://github.com/yang-mills-group/
- https://github.com/yang-mills-group/YM
- https://github.com/yang-mills-group/OpenAI-YM-20261028
- https://www.kitp.ucsb.edu/sites/default/files/3rd-Statement-About-Quantum-YangMills-Theory_Nov-9.pdf

## What can actually be imported

The pinned source revision is `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The public theorem `YangMills.jointExistence` constructs a Wilson family for each compact matrix gauge group with simple nonabelian Lie algebra. At each fixed physical volume there is an ultraviolet correlation limit; a refinement of any increasing volume sequence then gives an infinite-volume hierarchy, reconstruction, an operator product expansion, and a trace-field test of interaction. The committee assessment interprets the result as an interacting relativistic pure gauge theory. Neither uniqueness of the infinite-volume limit nor a mass gap is asserted.

The model in `PublicWilson.lean` is fixed, not an arbitrary gauge-invariant probability measure:

$$
\frac{\exp\!\left[-\beta\sum_p
 \left(1-\frac{\operatorname{Re}\operatorname{tr}U(p)}{\dim\text{(chosen faithful group representation)}}\right)\right]
 \prod_{\text{links}}dU}
 {\int\exp\!\left[-\beta\sum_p
 \left(1-\frac{\operatorname{Re}\operatorname{tr}U(p)}{\dim\text{(chosen faithful group representation)}}\right)\right]
 \prod_{\text{links}}dU}.
$$

There is no fermion field, fermion representation parameter, Pfaffian, or admissibility indicator in this definition. The faithful matrix representation describes the gauge group; choosing its adjoint matrix realization does not introduce adjoint fermions. For SU(2), replacing the faithful fundamental realization by its nonfaithful adjoint image would also replace the global gauge group by SO(3).

Pinned primary definitions:

- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicWilson.lean
- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicTheory.lean
- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean
- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/Solution.lean

Armstrong, Hairer, and Gubinelli's source-linked reading guide is useful for navigating the definitions, but its explanatory proof remains work in progress:

- https://mgubi.org/yang-mills-informalization/statement.html
- https://mgubi.org/yang-mills-informalization/index.html

## The unfilled transfer

The repository's compact regulator differs in at least two independent terms: the hard fundamental admissibility restriction and the massless adjoint Majorana Pfaffian. Its native blocked gauge action is also different from the one-plaquette Wilson action; the Wilson model in the introductory comparison should not be confused with this native action. None of those deformations is an argument of the released Wilson theorem. Its conclusion does not assert stability under them. Existence of a positive finite-cutoff reweighting cannot replace that missing assertion. `transfer_bounds.md` derives sufficient quantitative criteria for bosonic marginal tightness only. More decisively, `admissibility_support.md` proves that the hard admissible event has Wilson probability tending to zero under its explicitly stated logarithmic-coupling growth condition. Every normalized density supported there has divergent global Lp norms relative to Wilson measure. Thus those global-density criteria cannot furnish this transfer; a direct admissible construction or a theorem about suitable coarse observables is needed. This is an obstruction to a proposed argument, not to the target theory.

Even a future existence theorem for the bosonic marginal with this Pfaffian would not by itself give all gluino correlation functions. Their unnormalized densities are Pfaffian minors. On nonzero-index components the vacuum Pfaffian vanishes identically, while appropriately saturated minors can be nonzero. Suzuki explicitly retains a mass until the zero-mode factors cancel against contractions. See his equations (4.5)–(4.6), not an inverse Dirac formula evaluated after setting the mass to zero.

Primary source: https://arxiv.org/html/hep-lat/0009036v4

## The further supersymmetry condition

Suzuki's 2012 theorem identifies the chiral and supersymmetric limits **to all orders of a perturbative series**. Its note added in proof explicitly describes the equality of mass-subtraction coefficients as an equality of power series in the bare coupling. It does not supply a nonperturbative remainder estimate in the lattice spacing. The quantum master equation for gauge transformations likewise does not supply this estimate.

Primary source: https://arxiv.org/html/1202.2598v3

To infer supersymmetry from a constructed continuum gauge–gluino theory, one needs renormalized current insertions, contact terms, and the disappearance of the exact lattice supersymmetry defect in all relevant correlation functions. The hard admissibility boundary contributes an additional term, displayed explicitly in `transfer_bounds.md`. A claimed theorem importing only pure Yang–Mills existence and perturbative symmetry restoration would leave both the matter construction and this Ward-limit argument unproved.

## Finding

The public pure-gauge construction is substantial usable mathematical input, but no public theorem located in the checked primary materials supplies a continuum limit with one massless adjoint Weyl/Majorana fermion. The announced QCD and chiral SU(5) work cannot currently be specialized to that representation from accessible hypotheses. This audit therefore does not establish four-dimensional N=1 SU(2) Yang–Mills existence.
