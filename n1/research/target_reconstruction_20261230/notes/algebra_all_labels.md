# The algebra of the two fluxes on all labels, without the stress tensor

*Status: an argument on paper, ours, not reviewed. It is not proved in Lean. The estimates are those of the notes cited, in `n1/research/overlap_adjoint_20261205/`, and conditional as they are.*

**What it is for.** `LabelLaws.algebra` is asked for every label `v`. `Statements/CurrentInputs.lean` derives the flux of the momentum from it. The notes prove the two in the other order: *Schedule symmetry*, Lemma 1 (b) extends the flux of the momentum to all labels, and Theorem 2 (c) then gives the algebra. With `CurrentInputs` that route is correct, but it proves `momentum` twice, and it would be a circle if `momentum` were then taken from `CurrentInputs`. The argument here does not use `momentum`.

**Notation.** `ω` is the Euclidean functional of all local fields. `q` and `q*` are the fluxes of one component of `S` and of one component of `S*` through a small closed surface around a field, `J` and `J*` these currents, `∂` the derivative in the direction of `{q,q*}`, and `a` its coefficient. `M` is the current multiplet.

**Given.**

1. `{q,q*} = a ∂` on `M`: *Supercharge algebra* (`overlap_supercharge_algebra_dec25.md`), Theorem 4, (32); for the present functional through the comparison map of *Older fields* (`overlap_schedule_older_fields_dec26.md`), Theorem 2.
2. `J`, `J*` are conserved beside every word, so a flux does not depend on the surface: *Schedule symmetry* (`overlap_schedule_symmetry_dec26.md`), Lemma 1 (a), for the currents.
3. Density: for a local field `O`, finitely many words `W_i` at a distance and an open set `U` around the support of `O` there are combinations `E_n` of `1` and of words of `M` in `U` with `[E_n W_i] → [O W_i]` for all `i`. This is *Schedule generation* (`overlap_schedule_generation_dec26.md`), Theorem 2 (a), down to dimension 9/2, then *Older fields*, Theorem 3.
4. `ω` is invariant under translations.

**Claim.** `ω({q,q*}O · W) = a ω(∂O · W)` for every local field `O` and every word `W` at a distance from it.

**Proof.** Take two nested shells around the support of `O`, away from `W`, and `U` inside the inner one. `q q* O` is the flux of `J` through the outer shell of the flux of `J*` through the inner shell; `q* q O` has the currents exchanged. Both are written with smooth functions on the shells, so `ω({q,q*}O · W)` is a sum of terms `± ω(O · (shells) W)`, where `(shells) W` is one of the two words with a component of `J` and one of `J*` in the shells and `W` outside.

*Translated words.* Let `∂W` be the sum over the factors of `W` with the derivative on one of them. By 4, `ω(∂O · W) = -ω(O · ∂W)`, and the same for `E_n`.

*Density.* Choose the `E_n` of 3 for the finitely many words `(shells) W` and the terms of `∂W`. By 4 all supports can be moved into `x₄ > 0`; the scalar products with the vacuum converge.

*On words of `M`.* Let `E = O_1 ⋯ O_k` with the `O_i` in `M` and disjoint supports in `U`. By 2 the shells can be replaced by small shells around the single factors. Beside the factors, `q` and `q*` act by the Leibniz rule with the sign for moving an odd current. In `q q* E + q* q E` the terms in which the two fluxes surround different factors cancel in pairs, since the two currents are odd. The terms with both fluxes at the same factor give `{q,q*}O_i = a ∂O_i` by 1. If the flux around a field contains a number times `1` (the vacuum energy density `e`, in the flux of `q` around `J*`), nothing changes: the flux of `1` is zero, so the number occurs only where the other flux is at another factor, and there it goes out with the other order like every cross term. So `{q,q*}E = a ∂E` beside every word, `1` included, and `e = 0` is not used.

Together:

    ω({q,q*}O · W) = lim ω({q,q*}E_n · W) = a lim ω(∂E_n · W) = -a lim ω(E_n · ∂W) = -a ω(O · ∂W) = a ω(∂O · W).    ∎

**What is not used.** No stress tensor and no flux of the momentum, no rotation (Step 17), no surface at a large distance, no `e = 0`. 

**The density theorem does not use `momentum`.** We read this in the proofs of *Schedule generation*, Theorems 1 and 2; *Older fields*, Theorems 2 and 3; *Cubic generation* (`overlap_cubic_generation_dec26.md`), part (1) of Theorem 1; *Generation* (`overlap_generation_dec26.md`), Theorem 1; *Cubic transfer* (`overlap_cubic_transfer_dec26.md`), the first part of Corollary 2; *Higher action* (`overlap_higher_action_dec26.md`), Lemma 2. *Cubic generation* proves density and the flux of the momentum in one induction, but its density part uses only the density of the lower dimensions. *Not read*: the notes cited in these proofs for the estimates themselves.

**What does not work.** The claim cannot be taken from the global Ward identities of `δ` and `δ*` in this package: they come from `ConeFromFlux`, and `LabelLaws.algebra` is one of its hypotheses.
