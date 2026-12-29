# Energy laws and smooth Weyl sequences in a theory satisfying SYM

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The input theory and mass gap implication are those of
[Hope7Happiness and Claude Opus 5.6](../gap_of_theory_20261227/README.md).
This extends the [sharp threshold result](../lean_h1_physical_threshold_20261230/README.md).

## What the implication says

[EnergyConclusion](EnergyConclusion.lean) proves `GoT.Energy.full : GoT.Energy.Exact`.
[EnergyClaim](EnergyClaim.lean) and [EnergyExact](EnergyExact.lean) state it using
only [the original definitions](../gap_of_theory_20261227/GoT/Defs.lean).
Take any theory satisfying `GoT.SYM`. Write $e>0$ for the greatest positive $d$
such that the original translation spectrum satisfies `SpectrumIn (gapped d)`.

* Every Hilbert vector $x$ has a unique finite positive energy law $m_x$.
  Its Fourier transform with positive sign is the diagonal matrix element of the original
  time translations. The atom at zero has weight $|\langle\Omega,x\rangle|^2$.
* For any Borel set $B$, all the $m_x$ vanish on $B$ exactly when
  $0\notin B$ and $B\cap(e,\infty)$ has Lebesgue measure zero.
  In particular the endpoint itself has zero weight and every open interval
  above it is detected by some vector. The detecting vector may depend on $B$.
* A real number $u$ admits smooth, vacuum-orthogonal, orthonormal vectors $v_n$
  with $\|P_0 v_n-u v_n\|\to0$ exactly when $u\ge e$.
  Here $P_0$ is the theory's own generator on `T.U.smooth`.

The second statement concerns the common null sets of all vector measures. It gives
no lower density for a fixed vector or probe. An atom in the **invariant mass** law
would be consistent with this energy result. The theorem gives no particle multiplicity.

## Proof and source correspondence

| Input or step | Lean proof |
| --- | --- |
| [Translation law](../gap_of_theory_20261227/GoT/Defs.lean) and the [model extracted from SYM](../lean_h1_physical_threshold_20261230/TheoryModel.lean) | [Marginal](EnergyMarginal.lean) pushes the joint spectral measure forward to energy. [Uniqueness](EnergyUnique.lean) uses characteristic functions. [Law](EnergyLaw.lean) transfers the universal test to this marginal. |
| Vacuum projection and energy cuts | [Ground](EnergyVacuum.lean) evaluates the atom. [Window](EnergyWindow.lean) equates flat cuts with the vanishing of every vector law on the intervening half-open interval. |
| Lorentz covariance for a common null set | [Sections](EnergySections.lean) interchanges the two almost-everywhere statements. [Upper](EnergyUpper.lean) intersects the full-measure sets for two opposite boost directions before choosing the sign at each momentum. |
| Reverse implication to Lebesgue nullity | [Ray](EnergyRay.lean) uses the intermediate value theorem and the null-image property of a differentiable map. One sign gives a positive leading coefficient, hence the boost orbit covers every higher energy. [Faithful](EnergyFaithful.lean) then uses nonflat cuts and a countable rational cover. |
| Converse and endpoint | [OffGround](EnergyOffGround.lean) applies [positive energy absolute continuity](../lean_h1_euclidean_gap_20261230/EnergyDensity.lean), the future cone and the flat interval through $e$. [Class](EnergyClass.lean) and [Active](EnergyActive.lean) give the equivalence and strict growth on every interval above $e$. |
| Hamiltonian approximation in the original smooth domain | [Band](EnergyBand.lean) normalizes the difference of two prescribed nested cuts. [Residual](EnergyResidual.lean) uses orthogonality to the entire lower band. [Sequence](EnergySequence.lean) uses disjoint bands with endpoints $u+1/(n+1)$. [Below](EnergyBelow.lean) excludes smaller energies using the variational floor. |

The [manifest](declarations.tsv) lists every new explicit declaration.
The type and value dependencies of `full` reach 13,628 distinct project names
in 1,497 modules. They include 56 of the 59 original SYM field projections.
The three absent projection names are `J_dim`, `Θ_dim` and `Θ_conserved`.
This is a syntactic observation. The theorem retains **all** of `SYM T`.
In particular, the short-distance, current and stress laws, the ring relation
and the nonzero condensate must hold in the same theory and vacuum.
See the [original scope](../gap_of_theory_20261227/NOTES.md).
This supplies neither a lattice realization nor the U1 transfer. No score change.

## Reproduction

Use Python 3.10 or later and Lean 4.19.0 with the built Lake libraries of
[the formal project](../mass_gap_formal_20261227). From this directory run

~~~sh
python3 -I -B -W error energy.py --sources-only
python3 -I -B -W error energy.py --jobs 8
~~~

The first command checks source pins and constructs the replay client.
The second builds the entire closure in a temporary directory with `--trust=0`,
compiles the statement files separately and runs the kernel replay.
Use `--lean` and repeated `--library` arguments for alternative tool paths.
The option `--replay-only STAGE` takes source-matched objects in module layout
and skips the full build. All five statement objects are still rebuilt apart
and compared byte for byte. The inherited verifier's message about two files
refers to the original pair. The additional files are `TheoryClaim`, `EnergyClaim`
and `EnergyExact`.

[energy.py](energy.py) pins the [previous verifier](../lean_h1_physical_threshold_20261230/threshold.py),
its transitive inputs and [four further modules](more.json). Its client preserves
the original gap check and the sharp threshold check. It verifies the exact
conclusion type, declaration kinds and module ownership and submits the combined
closure to a fresh kernel.

The recorded CPU run verified 2,155 existing source and object pairs, built the remaining
23 modules (19 new and four additional imports) and used replay mode. The new modules
contain 25 theorems and five definitions. The replay accepted 2,178 project modules,
10,122 modules in all, and 71,438 constants. It checked all 75 named declarations
across the two extensions. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. The extended kernel client had SHA-256
`f5fa8e08fc24ac1c87ab9e0403eab86af16de28c6003455fd962c58113cb50be`.
