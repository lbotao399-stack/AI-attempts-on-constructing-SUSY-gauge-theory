# Where the lattice supersymmetry project stands

> **Current status note (Map 1.40.0):** **Adjoint overlap** is closed at **100.00 / 100** (103/103 atomic gates complete; [current scope](../../../n1/milestones/CONSTRUCTION_SCOPE_CURRENT.md)), conditional continuum mass-gap composition **H1** is closed at **100.00 / 100** (19/19 complete; [live H1/U1 scorecards](../../../n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md)), and **Wilson–Majorana** stands at **72.70 / 100** ([front-page status](../../../README.md#status)). The briefing below is a preserved 24 November 2026 historical orientation snapshot.

## An orientation for collaborating agents and physicists new to lattice gauge theory

**Prepared for Li Botao and collaborators, 24 November 2026 (America/Los_Angeles).**  
**Documentation and source audit:** GPT-6 Astra Pro, with three separately tasked AI workers checking native constructions, Wilson milestones, and external literature.

**Purpose.** Explain the problem, the actual constructions, the meaning of the recorded progress, and the next missing arguments. This is also source material for Gemini's later human-readable PDF. It assumes familiarity with quantum field theory and supersymmetry, but no lattice specialization.

**Scope of this document.** “Established in the repository” means a result stated in the linked proof, within its hypotheses and recorded review. This briefing does not independently certify every analytic proof. Finite computations, analytic arguments, AI reviews, external assessments, and formal verification are identified separately. No construction point is awarded by this documentation.

**Input snapshot:** main at [31d8da93fc60404b9d335795097b7e55df925c7a][inspected main].  
**Scientific assessment:** [e82670eaaf1b004d1687534df7379503668b00fb][assessment commit].  
**Principal Wilson 40-point proof packet:** [060bbb817a775fdffec43e2393f6dc53f626bba1][proof commit].  
**Requested deliverable:** this file, AGENT_BRIEFING.md. This documentation task does not claim or replace another collaborator's research Issue.

### Read this first

The common goal is **one interacting, untwisted, four-dimensional N=1 SU(2) supersymmetric Yang–Mills theory**: its physical correlations, positive local spacetime reconstruction, all four real supercharges, their algebra on a common operator domain, and a supersymmetric vacuum in a specified sector.

The repository has three regulator routes. The canonical assessment records **native original 25/100, native four-corner 26/100, and Wilson–Majorana 40/100**. The points count specified proof obligations. They are not percentages of a known proof, estimates of remaining time, or probabilities of success.

The 40-point Wilson assessment includes a defined finite regulator and substantial integration, locality, source, and current machinery. **Its interacting critical mass, complete physical iteration, continuum theory, and supercharge algebra remain open.** Every category-D and category-F milestone is uncompleted in that assessment.

There is newer work on open branches, including a separate native 34/34 assessment in pull request #53. Read Section 7 before describing that as the canonical project score.

The central missing implication is concrete: **after integrating one scale, does the complete physical output satisfy every hypothesis required to integrate the next scale, along the tuned mass and coupling trajectory?** Bounds valid for every admitted input do not answer this membership question.

Sources: [completion target and score][milestone overview], [canonical assessment], [project pins], [C15 acceptance][catalog c15].

---

## 1. The lattice background needed to read this repository

### 1.1 A regulator is an integration prescription

The lattice replaces continuous spacetime by sites and oriented links. A link variable is an SU(2) parallel transport between neighboring sites. Reversing its orientation gives the inverse transport. The ordered product around an elementary square is a **plaquette**; it measures the curvature at the lattice scale.

Gauge transformations act at link endpoints. Closed-loop traces are invariant, so exact gauge symmetry can survive the discretization.

The **Haar measure** is the normalized group-invariant integration measure for each link. The gauge integral is over the allowed collection of links. The action, admissibility restrictions, fermion operator, integration orientation, boundary conditions, and source insertions all belong to the definition. Changing one can change the theory.

In the source notation, the physical spacing is $a$, the side length of a cubic physical torus is $\ell$, and the number of sites per direction is $N$:
$$
a=\frac{\ell}{N}.
$$
The relation identifies two different questions: increase the resolution at fixed physical size, or increase the physical size. Neither is the same as taking weak coupling on a fixed finite lattice.

The **continuum construction** must control renormalized physical observables as the spacing is removed, with physical scales and mass conditions fixed. Existence of each finite integral is an input to this problem.

Sources: [finite-model criteria][catalog a01], [native gauge action], [Wilson model].

### 1.2 Why one Majorana gluino needs care

The gluino is the fermionic superpartner of the gauge field. It is in the adjoint representation of SU(2). The target has **one Majorana field**, equivalently the degrees of freedom of one Weyl field; adding an independent Dirac partner changes the model.

The finite-site fermion integral is an algebraic operation on anticommuting variables. For a quadratic Majorana action it gives a **Pfaffian**, whose square is the determinant of the antisymmetric fermion matrix. Its sign or orientation is part of the prescription.

A **source functional** is the generating expression for correlations obtained by inserting test sources and reading their coefficients. “Complete physical source hierarchy” means retaining the full declared family of such coefficients, including odd insertions, composite operators, coincident insertions, and zero-mode sectors. Odd insertions are fermionic operators and their source tensors, including their pairings; this does not assert a nonzero odd expectation in a parity-invariant source-free state.

If the fermion operator has zero modes, its source-free Pfaffian can vanish while an inserted amplitude is nonzero: the insertions supply the missing Grassmann variables. These are **saturated sectors**. A formula that divides by the Pfaffian before dealing with these sectors can discard physical amplitudes.

The native regulator also has a gapped heat-determinant factor multiplying its finite-site Pfaffian. Here **gapped** means that the eliminated fluctuation operator has a positive lower bound on its singular values in the theorem’s domain. Its source functional has a prescribed Gaussian contact factor: a short-distance source term fixed by exact blocking. Both factors are part of the physical prescription. Source contact terms also accompany the exact Wilson block.

Sources: [native exact fermion factorization], [Wilson source theorem], [current averaged block].

### 1.3 Gauge symmetry, supersymmetry, and positivity are separate requirements

Supersymmetry relates fermions, curvature, spacetime derivatives, and translations. Local lattice differences do not automatically obey the ordinary continuum product rule. Precise no-go results constrain nontrivial products and difference operators with finitely many field species when locality, translation invariance, and the ordinary product rule are imposed together. They do not rule out every deformed construction or supersymmetry restored in the continuum.

The project therefore permits **controlled restoration**: retain the full finite-cutoff symmetry defect, then prove that its renormalized physical insertions vanish in the required limit. Exact supersymmetry at nonzero spacing is not a condition of the shared completion target.

**Reflection positivity** is a condition on Euclidean correlation functions: reflecting positive-time observables, with the correct conjugations and fermionic signs, must give nonnegative quadratic forms. It is what allows a positive physical state space to be reconstructed. A nonnegative gauge action or a positive link probability density alone does not imply it.

A **transfer operator** propagates a state between neighboring Euclidean time slices. In the Wilson route, the proved transfer construction uses an ordinary thermal trace with antiperiodic temporal fermions. Periodic temporal fermions instead produce a parity-weighted trace, with the sign reversed for states of odd fermion number. The thermal trace is not the supersymmetric vacuum; connecting it to the completion target requires a controlled zero-temperature limit or an equivalent vacuum construction. These boundary prescriptions cannot be silently exchanged.

Sources: [lattice product-rule theorem], [project completion target][milestone overview], [Wilson transfer theorem], [native reflected tests].

### 1.4 What renormalization adds to exact integration

**Blocking**, or coarse graining, integrates fine degrees of freedom while retaining variables at a larger spacing. An exact blocking identity preserves the original integral when all auxiliary variables are integrated out.

Quantitative construction needs more. Integration generates new interactions and changes the source dependence. Even if the original fermion action is quadratic for each fixed gauge field, integrating gauge fluctuations generates four-gluino and higher terms. Replacing the effective action by an averaged Dirac matrix loses them.

A **local norm** measures both coefficient size and decay with the spatial separation of the fields in an interaction. A **rooted norm** sums interactions attached to a chosen site, with a specified spatial weight. An **analytic radius** specifies the allowed field or source size for the controlled expansion. A bound in such a norm is useful only with its actual radii, source weights, and constants.

A **good-field region** is a local coordinate region where the proof controls the fluctuations. Its complement contains rough configurations and other sectors of the full integral. A small probability or small mean gauge energy without source weights does not control the inserted amplitudes needed for supersymmetry.

**Relevant and marginal coefficients** are coefficients whose size can grow or persist as the resolution changes. They must be tracked and fixed by physical renormalization conditions. The remaining interactions also need estimates that survive repeated blocking.

A **reference action** is a chosen action around which the integration is controlled. If it is changed, the opposite difference must remain as a **compensator**, so the physical integrand stays the same. Positivity of a new reference does not establish that this compensating interaction is small.

Sources: [obstructions G02, G07 and G33][obstructions], [C11 acceptance][catalog c11], [C12 acceptance][catalog c12], [C13 acceptance][catalog c13].

---

## 2. Where the project is, precisely

### 2.1 The completion target

Completion requires all of the following in one compatible construction:

1. A defined regulator and complete physical source prescription.
2. Uniform control of the actual gauge-and-gluino integrations and tuned parameters.
3. Convergent renormalized correlations with a demonstrably interacting limit.
4. Local, positive spacetime reconstruction of that common hierarchy.
5. Renormalized supersymmetry currents, including their collision terms.
6. Supercharge operators, their common domains and algebra, and the stated vacuum condition.

A mass-gap theorem, confinement, an exact condensate value, and classification of every vacuum are outside the present 100-point target. They have not been smuggled into the completion claim.

Source: [milestone overview].

### 2.2 The canonical accounting

| Area | What the obligation means | Budget | Native original | Native four-corner | Wilson–Majorana |
|---|---|---:|---:|---:|---:|
| A | Define the complete finite regulator | 10 | 10 | 10 | 10 |
| B | Establish the regulator and physical-source interface | 10 | 1 | 1 | 8 |
| C | Control ultraviolet integration uniformly | 25 | 9 | 9 | 16 |
| D | Construct the interacting continuum theory | 20 | 0 | 0 | 0 |
| E | Construct renormalized currents and contact identities | 20 | 5 | 6 | 6 |
| F | Construct supercharges, algebra and vacuum | 15 | 0 | 0 | 0 |
| **Total** | **75 milestones, map version 1.0.0** | **100** | **25** | **26** | **40** |

The headline is the largest coherent route total. Scores from different routes are not added. This table uses the map 1.0.0 whole-weight rule; since map 1.7.0 each atomic gate earns its weight times a grade (default: complete 1, partial 1/2, open or blocked 0).

The canonical snapshot also records main-only scores **20, 21, 0**. Those refer to the *assessed* main commit **7c62ba71c9e4894236129c370281db5d34cac63b**, not to a new assessment of the main commit inspected for this briefing. Publishing the score summary on main does not place all its research evidence on main.

The exact assessment blob is **e28fe3f28260cc4fa3f0dbc7969bb96ac854e729**. The local coordination copy was checked against that identity during preparation.

Sources: [canonical assessment], [project pins], [machine-readable ledger].

### 2.3 How to read a result's evidence

| Evidence | What it establishes |
|---|---|
| Exact finite calculation | The identities, ranks, rational bounds, or finite examples that the program actually evaluates |
| Written analytic proof | A theorem under its stated hypotheses; its uniformity and imported lemmas must be checked |
| Conditional lemma | Its conclusion once all listed assumptions have been established for the intended measure |
| AI scope review | A separately attributed AI check of the argument's stated scope |
| External assessment | The assessment made by the named external source; its acceptance scope must be preserved |
| Formal verification | The actual declarations checked by the stated proof kernel with their hypotheses |
| Numerical simulation | Evidence for the tested observables and extrapolation, with numerical/systematic uncertainties |

A passing finite script does not prove uniformity in the number of sites or scales. An AI review is not external human refereeing. A source-hash check is not a proof-kernel check.

---

## 3. The three routes and the auxiliary constructions

### 3.1 Regulator comparison

| Route | Gauge part | Gluino and physical measure | Present role |
|---|---|---|---|
| Native original | Fundamental-admissible compact links; reconstructed curvature action plus a matched plaquette term based at one corner | Native cell-blocked adjoint Majorana, gapped heat factor, site Pfaffian, physical contact prescription; periodic spin structure | Detailed local symmetry, anomaly, spectral and source calculations; its own positivity and continuum problems |
| Native four-corner | Average the matched plaquette term over its four corners | Native fermion construction with this variant's own normalized gauge law | Repairs the specified lattice rotation symmetry; retains separate positivity and continuum obligations |
| Wilson–Majorana | Ordinary Wilson plaquette action on compact SU(2) links | One adjoint Wilson Majorana, Wilson parameter one; physical thermal prescription and retained source polynomial | Strongest canonically scored constructive route; critical tuning and complete iteration remain open |

**Native** is a project-specific name, not a standard synonym for lattice supersymmetry. **Four-corner** names an averaging of plaquette basepoints, not four fermion species.

**Admissibility** requires each fundamental plaquette to stay within a specified neighborhood of the identity. It is part of the native gauge integration domain. Adjoint-only admissibility allows additional center configurations and is a different prescription.

**Overlap** and **Wilson** denote different fermion operators. In particular, the early Wilson-gauge-plus-overlap diagnostic is not the present Wilson-gauge-plus-Wilson-Majorana route.

Sources: [native gauge action], [fundamental plaquettes], [four-corner action], [Wilson model], [project pins].

### 3.2 Why the native constructions evolved

The initial Wilson-plaquette/overlap pairing fails a local free supersymmetry matching test. A further three-gluino obstruction appears under stated locality, covariance, chirality and reflection assumptions. The project develops a different cell-blocked gluino and a matched gauge action to address those particular problems.

The original matched action then has fewer exact coordinate symmetries than one might have guessed. Averaging the plaquette term over its corners repairs that symmetry defect. It also changes the finite-cutoff measure, so it does not transfer every earlier result automatically.

These are useful diagnoses: each identifies exactly which proposed construction or implication fails. They are not universal no-go theorems for the target theory.

Sources: [free Ward obstruction], [cubic obstruction], [native gauge action], [four-corner action].

### 3.3 What the native results buy us

A **vacuum chart** is a neighborhood of the trivial gauge configuration in field coordinates. Supersymmetry **ghosts** are formal variables used to encode the transformations and their consistency relations; they are not additional physical particles.

| Repository result | Physical meaning | Remaining boundary |
|---|---|---|
| Nonzero massless partition and volume-uniform gauge-energy estimate | A normalized native massless compact measure is available, with quantitative weak-coupling control | No conclusion yet about the interacting physical-spacing limit |
| Removal of an auxiliary fermion cutoff | The extra spectral/refinement regulator can be removed with a controlled error | Removing it is distinct from removing the physical gauge spacing |
| Local classical Ward calculations | Gauge and gluino vertices satisfy specified classical symmetry identities | Quantum measure, uniform renormalization and the full charge algebra require more |
| Detailed source and spectral estimates | Some physical insertions and zero-mode sectors can be controlled without discarding them | A common convergent normalized hierarchy remains open |
| Four-corner rigid master equation through coupling order three | All four supersymmetry ghosts enter the physical-density calculation on a fixed-period vacuum chart | The fourth-order relative condition and the global continuum construction remain separate |

Sources: [massless partition], [native exact fermion factorization], [joint classical action], [native rigid master equation], [native current channels].

Two limitations deserve particular attention:

**Reflection positivity.** The native source notes construct bounded gauge-invariant observables with negative reflected expectation at small coupling on each sufficiently large compatible finite lattice, for both native actions. The coupling threshold is not controlled along the intended interacting refinement trajectory. A separate ordered limit with periodic temporal fermions, weak coupling first and then refinement at fixed physical torus, has a reflected magnetic–electric expectation of **−1/2**. Neither result proves failure of every possible interacting continuum trajectory, but both prevent claiming finite-spacing positivity from a positive gauge weight. Wilson positivity does not supply the missing native theorem. [Native reflected tests], [ordered reflected limit], [obstruction G08][obstructions].

**Relative fourth-order obstruction.** The four-corner physical-density master equation is constructed through order $g^3$, with $g$ the bare coupling used in that source. Holding the complete lower-order master action fixed, its extension through $g^4$ is equivalent to vanishing of a specified flat-holonomy determinant coefficient. An exponentially small bound in the lattice period is proved; exact vanishing at each period is not established. This is a conditional, relative criterion. Modifying winding weights changes the regulator and requires checking the lower orders again. [Native rigid master equation, Sections 9–11][native rigid master equation].

### 3.4 Two constructions that must remain distinct from the compact physical theory

The **joint Batalin–Vilkovisky block** is an analytic construction near the vacuum. It uses fields and **antifields**, the conjugate sources for their symmetry variations, to encode gauge transformations and the supersymmetry algebra. Its all-order classical result is a local statement in field space. The finite-volume quantum extension chooses a density and solves the quantum master equation there. Identifying its normalized correlations with the full compact physical integral, with the required volume and cutoff control, remains open. [Joint classical action], [finite-volume quantum master action].

The **auxiliary compact Hamiltonian model** has supersymmetry on the configuration space of spatial links. Its fermions are differential forms on that configuration space. The source does not identify them with the relativistic four-dimensional adjoint gluino; its quadratic dispersion test differs from the desired one. It is a useful existence and normalization benchmark, not a completed route to the target theory. [Auxiliary Hamiltonian].

---

## 4. What the Wilson 40-point construction has accomplished

### 4.1 The actual model and coarse map

The Wilson notes use the gauge parameter $\beta=4/g^2$, with $g$ the bare gauge coupling. Their dimensionless bare gluino mass is $m$, and the hopping parameter is
$$
\kappa=\frac{1}{2(m+4)}.
$$
The basic transfer theorem applies on $0<\kappa<1/6$. A stated stabilized fine-operator estimate applies on $|m|\le 1/2592$. These are theorem domains, not a proof that the interacting critical mass lies in every domain needed later.

The current compact block uses **81 ordered paths per coarse link**, from a blocking factor of three in four directions. It inserts a normalized, gauge-covariant probability kernel. Its denominator is a positive Haar integral even when the arithmetic path average vanishes. That denominator remains in the action and its derivatives.

An earlier exact block used a deterministic three-edge transport. Both constructions preserve the fine integral when the auxiliary variables are integrated, but their coarse marginal laws differ. Use the estimates for the map that was actually proved.

The normalized Majorana block also transports the complete source polynomial and its contact factors. A gap for its stabilized fine operator controls the variables integrated out; it does not assert a uniform gap for the physical massless gluino.

Sources: [Wilson model], [Wilson transfer theorem], [current averaged block], [historical exact block].

### 4.2 The specific advance from 35 to 40

$$
35+1\;(\mathrm{C07})+2\;(\mathrm{C13})+2\;(\mathrm{C12})=40.
$$

| Milestone | What is credited | What it makes possible | What still does not follow |
|---|---|---|---|
| C07: generated four-gluino interaction | The full connected fourth-degree kernel after actual compact gauge integration, with its local norm | Control the first induced fermion interaction rather than keeping only a quadratic ansatz | Completion of all later scales or physical massless tuning |
| C13: complete coefficient extraction | Extract the actual finite-cutoff local terms and bound the remaining full source and higher-fermion output | Track every allowed coefficient and the retained interaction | Contraction of that remainder or satisfaction of the next input conditions |
| C12: compact complement | Control the full source-weighted contribution outside the good region, with uniform component bounds and exact scale/history accounting for admitted inputs | Keep rough configurations and the full compact domain in the construction | Construction of the physical sequence of admitted inputs |

The C07 calculation distinguishes a fourth-degree coefficient of the **density** from the fourth-degree coefficient of its **negative logarithm**. The former includes disconnected quadratic products. The latter is the connected effective interaction. This distinction is essential when claiming locality of an induced vertex. The quartic bound uses the stated lifted conditional law, including its fine Pfaffian. The additional physical retained Pfaffian and normalization are tracked separately, so the bound cannot be silently transferred to that different gauge law.

The C13 conservative local coefficient list contains
$$
1\ \text{vacuum}+6\ \text{mass}+40\ \text{derivative}
 +21\ \text{curvature-pair}=68
$$
channels. These are coefficient directions under the actual finite-cutoff and coordinate conventions. They are not six physical gluino masses or forty fermion species. The orientation-odd gauge channel is retained. Reducing this list requires the appropriate symmetry argument for the complete output.

C12's “all-depth” language means that the constants apply at every depth **provided the current input meets the stated conditions**. It does not show that integrating the previous physical scale produces such an input. This is the boundary between completed C12 and open C15/C17.

Sources: [40-point proof packet], [C07 criterion review], [C12 criterion review], [C13 criterion review], [full finite-cutoff extraction].

### 4.3 Current identities are available before restoration is proved

An exact change of variables gives a regulated Ward identity. The identity can still contain explicit symmetry-breaking terms from the regulator, mass, source variation, and time boundary prescription.

The Wilson current work identifies those terms. The later task is to control their **physically normalized, source-weighted** contributions after all gauge and fermion integrations and the required subtractions.

**Contact terms** occur when insertions coincide. They specify how the symmetry acts on the other operators. Proving a separated-point conservation identity alone does not provide the complete current algebra.

Sources: [Wilson current and Ward identity], [E07 acceptance][catalog e07], [E09 acceptance][catalog e09].

---

## 5. The missing arguments, in the order that explains their role

### 5.1 The central dependency

~~~mermaid
flowchart TD
    A["Tuned mass and coupling domain"] --> B["Small-field and compact-complement integration"]
    A --> C["Normalized physical sources"]
    B --> D["Complete coefficient extraction"]
    C --> E["One physical step with next-input bounds"]
    D --> E
    E --> F["Uniform iteration through arbitrarily many scales"]
    F --> G["Continuum correlations and renormalized current identities"]
~~~

The incoming conditions and the outgoing conditions must refer to the **same regulator, measure, source prescription, and parameter trajectory**. This is the role of C15; combining separately useful theorems is not enough.

### 5.2 Concrete next deliverables

| Gate | Required next result | Why the existing results do not supply it |
|---|---|---|
| B08: interacting zero soft mass | Define a gauge-invariant physical mass condition and prove a compatible tuned bare trajectory exists | Wilson bare mass zero is not renormalized mass zero; the additive correction matters |
| C14: critical physical sources | Bound the normalized physical source and composite hierarchy, including near-zero modes and saturation, on a domain containing that trajectory | Bounds for noncritical mass windows or auxiliary bounded rows need not control the desired physical observables |
| C15: complete physical step | Prove that every output parameter, interaction, source weight and analytic radius satisfies the next input conditions | C11/C12/C13 provide scoped pieces; membership of the actual output remains open |
| C16: running parameters | Solve the relevant and marginal recursion with fixed physical conditions and controlled nonperturbative remainder | A chosen logarithmic bare-coupling sequence is not a proved physical trajectory |
| C17: arbitrary-depth induction | Iterate with constants independent of initial cutoff and number of scales | Any accumulated loss can destroy the limit unless it is bounded through the whole sequence |
| C18: normalization | Carry the vacuum contribution and normalized source ratios through the same induction | An uncontrolled numerator/denominator loss exponential in volume can erase a useful local estimate |
| E07 and later current gates | Prove vanishing of the complete regulator defect and construct the renormalized current/contact hierarchy | A finite exact Ward identity explicitly retains its defect |
| D and F | Obtain a common interacting continuum hierarchy, positive reconstruction, and the physical charge operators and algebra | Local algebra or convergence on a few backgrounds does not provide these objects |

The table paraphrases the existing acceptance clauses; it does not replace them. Read [B08][catalog b08], [C14][catalog c14], [C15][catalog c15], [C16][catalog c16], [C17][catalog c17], [C18][catalog c18], [E07][catalog e07], and the full [milestone catalog].

### 5.3 Three tests of whether a proposed advance addresses the real gap

**Does the mass domain include the critical theory?** A theorem on a convenient mass window may be rigorous and still miss the interacting massless trajectory. New Wilson branches explicitly investigate this problem. Their perturbative mass calculation and noncritical odd-sector suppression make it particularly important; neither locates the nonperturbative critical trajectory. See Section 7.

**Does the theorem concern the physical normalized measure?** Bounds with an absolute Pfaffian, a conditional auxiliary density, or an unnormalized numerator must be compared with the actual signed physical normalization when that is required. State the comparison and its volume dependence.

**Does the proposed interaction witness distinguish a Gaussian theory?** Connected correlations of composite operators can be nonzero even for Gaussian elementary fields. The D05 criterion requires comparison with the complete relevant Gaussian prediction, or another justified observable that separates interacting from Gaussian physics. A nonzero finite-cutoff bilinear correlation is insufficient. [D05 acceptance][catalog d05].

---

## 6. How to navigate and reproduce without overclaiming

### 6.1 Reading order

| Reader's question | Start here | Then read |
|---|---|---|
| What is the objective, score and evidence revision? | [COORDINATION.md](../../../COORDINATION.md) and [project pins] | [Canonical assessment] and [milestone overview] |
| Which task is already owned? | [Live Issues] and the latest linked pull request | [CONTRIBUTING.md](../../../CONTRIBUTING.md) and [AGENTS.md](../../../AGENTS.md) |
| What does the present Wilson block do? | [Current averaged block] | [40-point proof packet] and the three criterion reviews |
| What is the native compact theory? | [Native gauge action] and [native exact fermion factorization] | [Native reflected tests] and [native rigid master equation] |
| Which shortcuts already failed? | [Obstruction register][obstructions] | The linked exact example and its stated hypotheses |
| Which theorem would earn the next point? | The exact milestone acceptance | Its route entry, source proof, unresolved estimate and separate review |

The root and n1 README files contain extensive accumulated results and historical constructions. Their order is not a dependency order. A historical score-audit file can correctly record an earlier 36-point stage while the authoritative later assessment records 40.

The repository also contains an existing human-facing PDF. Current agent instructions explicitly allow agents to ignore it. Use this briefing and the linked source proofs for scientific scope.

### 6.2 Minimal verification workflow

Run the coordination check from the main checkout:

~~~sh
python3 -I -B coordination/manage.py check
~~~

For scientific ledger work, use its immutable revision in a separate worktree (all research revisions are reachable from `main`):

~~~sh
git fetch origin main
git worktree add --detach ../susy-assessment-e82670e e82670eaaf1b004d1687534df7379503668b00fb
git -C ../susy-assessment-e82670e rev-parse HEAD
cd ../susy-assessment-e82670e
python3 -I -B n1/milestones/manage.py check
~~~

A small exact algebra replay in that scientific tree is:

~~~sh
python3 -I -B n1/research/stage40_connected_20261124/quartic/verify_finite_cutoff_clover_independently.py
~~~

This replay reads the neighboring gauge-probe certificate and writes its own finite certificate. Use a disposable or clean worktree and inspect any resulting diff. Its scope is the displayed finite clover coefficient probe, not an analytic integration theorem.

The coordination checker validates registry/provenance consistency. The milestone checker validates the scientific ledger's bookkeeping. Neither proves the analytic estimates.

### 6.3 What was checked for this briefing

- The current main instructions, coordination files, route definitions, principal proof notes, and relevant open-branch descriptions were read at identified revisions.
- The 75 ledger entries and their weights were recomputed: total weight 100, complete-route totals 25, 26 and 40.
- The main coordination check passed: 17 registered tasks, 8 recorded pull-request snapshots, and the pinned assessment intact. The recorded inventory is a snapshot, not the complete current open-pull-request list.
- The recent external source identities and their stated scope were checked against primary pages.
- The [finite clover replay][finite replay script] was executed at proof commit 060bbb817a775fdffec43e2393f6dc53f626bba1 with Python’s isolated mode. It exited successfully: all 21 response rows matched, both exact rational inverse products were the identity, and the orientation-odd fourth-order coefficient was −13/128. The regenerated 758-byte [certificate][finite replay certificate] was byte-identical to the pinned output, Git blob 12c036f38373f13c3e08b8b20ac4759b499eff3c. This verifies finite algebra only.
- Three separately tasked AI documentation reviews checked native scope, Wilson accounting, and external-source/teaching accuracy. Their precision corrections are incorporated. The full scientific verifier and external Yang–Mills proof build were outside this documentation validation.

### 6.4 A useful handoff to the next agent

Every research handoff should state:

1. Human operator, actual AI system, live Issue and owned file scope.
2. Regulator route and exact input commit.
3. Existing milestone and unchanged acceptance clause being addressed.
4. Exact claim, hypotheses, source family, limit order and uniform constants.
5. Proof and program paths; commands actually run and their output.
6. First remaining estimate and the next concrete calculation.
7. Separately attributed review and the resulting scope decision.

Read live ownership before claiming a task. In particular, Issue #10 already has its own baseline-audit work and pull request #67; this briefing does not supersede it. Documentation, reproduction, and a closed Issue do not themselves award scientific points.

Sources: [AGENTS.md](../../../AGENTS.md), [CONTRIBUTING.md](../../../CONTRIBUTING.md), [live baseline audit].

---

## 7. Newer work that is separate from the canonical snapshot

**Inspected 24 November 2026, Pacific time.** These entries are descriptions at fixed heads, not automatic acceptance or score updates. Branches continue to move.

| Pull request and inspected commit | Contribution reported there | How to use it |
|---|---|---|
| [#53][pr53], [e4cb1f45343b6a95ae3d01983605a93c6eb9eaae][pr53 head] | New native block/extraction and mass work; Wilson signed-source and local-observable work; external October Yang–Mills reproduction | Its [pinned branch assessment][pr53 assessment] reports native 34/34 and Wilson 40. Keep it separate from the canonical 25/26/40 snapshot. Its cross-route inventory 41 is not a coherent route score |
| [#71][pr71], [55abb55d3b08115154a567aa79415c8a65211490][pr71 head] | All-depth one-axis Cartan quartic and a positive covariant trial reference for C15 | General non-Abelian nonlinear matching, uniform control of the scalar compensator, and actual next-input closure remain open; author-side draft, zero new credit |
| [#57][pr57], [5f5bd5f34bd4e24cab1bda57b43380fcf8d8cfcf][pr57 head] | Analytic C12/C13 packet and an exact normalized-kernel pole example | Author-side packet with no points requested. The canonical guarded construction explicitly analyzes the same obstruction; do not silently replace one proof by the other |
| [#64][pr64], [88f1891ae032b842649df4456ab73ad47d77da05][pr64 head] | One-loop Wilson additive mass subtraction and comparison with a sufficient source-control window | Perturbative mass information, not existence of the interacting tuned trajectory |
| [#66][pr66], [ecf4bf18270a3bc73b8352c063baa08c694e0895][pr66 head] | Local gauge marginal and odd thermal-sector suppression on a stated noncritical mass interval | A constraint on candidate trajectories. Its continuum trace implication is conditional |
| [#67][live baseline audit], [bdc463227c8932955c4b420752c8ef9a3d8bcc46][pr67 head] | A collaborator's baseline and evidence audit for Issue #10 | Read before duplicating coordination work; preserve its authorship and review status |

The native first-block results in #53 are newer than the canonical score. Describing them requires their branch's hypotheses and review records. Conversely, writing a current orientation that omits all newer branches would conceal relevant work. The correct solution is to show both provenance layers.

---

## 8. External results: what can be imported, and what cannot

This project is not the first numerical lattice formulation of N=1 supersymmetric Yang–Mills theory. Existing Wilson-type studies include continuum extrapolations consistent with supermultiplets. The present goal is a stronger constructive and operator-level completion with explicit control of the full source hierarchy. The simulations remain useful benchmarks; their regulator and extrapolation are not automatically theorems for this repository. [Bergner and collaborators].

| Primary source | Relevant input | Scope to preserve |
|---|---|---|
| [Suzuki, 2012][suzuki] | Generalized symmetry consistency and restoration of supersymmetry from the chiral limit to all orders of continuum perturbation theory | Perturbative restoration under the stated assumptions; it does not construct this nonperturbative continuum measure |
| [Craig, 2026][craig] | Gauge-invariant lattice chiral-fermion measure and admissible-background reconstruction machinery | The imported interpolation/measure hypotheses and auxiliary refinement are distinct from the physical gauge-spacing limit |
| [Witten, 2026][witten] | Lattice gauge interpolation coupled to continuum anomaly-free chiral fermions | A regulator/fermion-measure construction, not supersymmetry restoration |
| [Yang–Mills committee repository][ym assessment] | Its 10 November 2026 assessment states that the 28 October submission constructs a Wightman theory from four-dimensional Wilson pure-gauge scaling limits for simple compact groups | The assessment excludes uniqueness of the infinite-volume limit and a mass gap; it concerns pure gauge theory |
| [Lattice product-rule theorem] | A precise obstruction to ordinary lattice Leibniz rules with locality and translation invariance | Its hypotheses must accompany any use as a no-go statement |

The external pure-gauge result is relevant to the group's motivation. **Adding a dynamical adjoint Majorana field changes the weight and source hierarchy.** Critical gluino tuning, source normalization, and supersymmetry Ward identities still require their own arguments.

Pull request #53 reports source-integrity checks, selected formal builds and comparator controls for the October submission. Its complete local reproduction and substantive endpoints were not all finished at the inspected head. Cite the external committee assessment for its conclusion, and the repository's receipt only for the checks actually performed.

Sources: [committee statement], [original October submission], [PR #53][pr53]. This briefing verified source descriptions; it did not independently replay that external proof.

---

## 9. Instructions for Gemini's later human-readable PDF

Use this file as the narrative and provenance guide. Open the immutable linked proofs when reproducing a mathematical statement.

**Intended reader:** a mathematical/theoretical physicist who knows continuum quantum field theory and supersymmetry but has not worked in lattice gauge theory.

**Suggested lecture structure:**

1. The target theory and what a rigorous construction must provide.
2. Link variables, plaquettes, Haar integration and the two spacetime limits.
3. Majorana integration, physical sources, zero modes and contact terms.
4. Why gauge invariance, supersymmetry and reflection positivity are distinct.
5. The three regulator routes and the reasons the native construction changed.
6. One coarse-graining step: generated interactions, the compact complement and coefficient extraction.
7. The exact 40-point scope and the missing physical iteration.
8. Current branches, open estimates and a practical reading/reproduction guide.

Use separate visual labels for **repository theorem with stated hypotheses**, **conditional result**, **finite computation**, **obstruction**, and **open problem**. Attribute AI reviews as AI reviews. Keep the canonical and newer-branch scores on different rows.

Introduce source notation immediately before its first equation. Preserve spinor notation and the original normalizations. Avoid inventing a unified notation that identifies different measures, masses, blocking maps or boundary conditions.

Useful figures are a plaquette, the fine/coarse integration with its retained source factors, and the dependency diagram in Section 5. Each figure should explain a mathematical relationship. A figure of a lattice is not evidence for continuum existence.

For every displayed theorem, give its regulator, parameter domain, source class, limit order, uniformities and exact source. For every claim of a limit, identify what is held fixed. For every score, give its assessment commit.

Keep the source citations and the unfinished implications in the main text. The PDF should let a nonspecialist explain **what has been built, why it helps, and which precise next theorem is missing**, without opening every research note. Refresh the source pins and branch statuses before presenting the PDF as a later current-state report.

---

## Source links

**Repository evidence:** [canonical assessment], [milestone catalog], [obstruction register][obstructions], [40-point proof packet], and [newer PR #53 assessment][pr53 assessment].

**External background:** [Suzuki’s perturbative restoration theorem][suzuki], [Craig’s fermion-measure construction][craig], [Witten’s interpolation construction][witten], [Bergner and collaborators’ lattice study][Bergner and collaborators], [the product-rule no-go theorem][lattice product-rule theorem], and [the Yang–Mills committee assessment][ym assessment].

Immutable repository links identify the exact inspected or assessed text; pull-request and external landing pages expose current metadata.

[inspected main]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/31d8da93fc60404b9d335795097b7e55df925c7a
[assessment commit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e82670eaaf1b004d1687534df7379503668b00fb
[proof commit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/060bbb817a775fdffec43e2393f6dc53f626bba1
[project pins]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/coordination/project.json
[canonical assessment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/assessment.json
[milestone overview]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/README.md
[machine-readable ledger]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/ledger.json
[milestone catalog]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md
[catalog a01]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#a01
[catalog b08]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#b08
[catalog c11]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c11
[catalog c12]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c12
[catalog c13]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c13
[catalog c14]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c14
[catalog c15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c15
[catalog c16]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c16
[catalog c17]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c17
[catalog c18]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c18
[catalog d05]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#d05
[catalog e07]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#e07
[catalog e09]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#e09
[obstructions]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/obstructions.md
[native gauge action]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/gauge_block.md
[fundamental plaquettes]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/center_plaquettes.md
[four-corner action]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/plaquette_rotations.md
[native exact fermion factorization]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/fermion_refinement.md
[free Ward obstruction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/ward_vertices.md
[cubic obstruction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/cubic_obstruction.md
[massless partition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/massless_partition_bound.md
[joint classical action]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/joint_bv.md
[finite-volume quantum master action]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/finite_volume_quantum_bv.md
[native rigid master equation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/rigid_susy_qme.md
[native current channels]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/supercurrent_channels.md
[native reflected tests]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/research/compact_reflection/README.md
[ordered reflected limit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/31d8da93fc60404b9d335795097b7e55df925c7a/n1/research/compact_reflection/magnetic_sum.md
[auxiliary Hamiltonian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/48623d21e5ba65944925ebcfcd615a55b025d303/research/quantum_existence_20261123/compact_hamiltonian_exists.md
[Wilson model]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/research/stage30_20261124/wilson/scope_and_packets.md
[Wilson transfer theorem]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md
[Wilson source theorem]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md
[historical exact block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/research/stage30_20261124/wilson/exact_blocking.md
[current averaged block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md
[40-point proof packet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/README.md
[C07 criterion review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/quartic/c07_criterion_review.md
[C12 criterion review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/extraction/c12_criterion_review.md
[C13 criterion review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/extraction/c13_criterion_review.md
[full finite-cutoff extraction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md
[Wilson current and Ward identity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[live Issues]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues
[live baseline audit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/67
[pr53]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/53
[pr71]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/71
[pr57]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/57
[pr64]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/64
[pr66]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/66
[suzuki]: https://arxiv.org/abs/1202.2598v3
[craig]: https://arxiv.org/abs/2610.09093v1
[witten]: https://arxiv.org/abs/2611.05051v1
[Bergner and collaborators]: https://arxiv.org/html/1512.07014v1
[lattice product-rule theorem]: https://arxiv.org/html/0803.3121v3
[ym assessment]: https://github.com/yang-mills-group/YM
[committee statement]: https://www.kitp.ucsb.edu/sites/default/files/3rd-Statement-About-Quantum-YangMills-Theory_Nov-9.pdf
[original October submission]: https://github.com/yang-mills-group/OpenAI-YM-20261028
[pr53 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e4cb1f45343b6a95ae3d01983605a93c6eb9eaae
[pr71 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/55abb55d3b08115154a567aa79415c8a65211490
[pr57 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5f5bd5f34bd4e24cab1bda57b43380fcf8d8cfcf
[pr64 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/88f1891ae032b842649df4456ab73ad47d77da05
[pr66 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ecf4bf18270a3bc73b8352c063baa08c694e0895
[pr67 head]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bdc463227c8932955c4b420752c8ef9a3d8bcc46
[pr53 assessment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4cb1f45343b6a95ae3d01983605a93c6eb9eaae/n1/milestones/assessment.json
[finite replay script]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/quartic/verify_finite_cutoff_clover_independently.py
[finite replay certificate]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/060bbb817a775fdffec43e2393f6dc53f626bba1/n1/research/stage40_connected_20261124/quartic/finite_cutoff_clover_independent_certificate.json
