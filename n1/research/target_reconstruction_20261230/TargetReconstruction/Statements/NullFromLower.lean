import TargetReconstruction.Statements.MomentumFromLower

/-!
# A field that vanishes beside the lowest fields vanishes beside all fields: statement

`IsNull G v` says that the field `v` is zero beside *all* words of labels. The notes calculate such equations beside words of the lowest fields. The rest is again the density of these fields:

* `NullOn W M v`: the smeared field `v` is zero beside words with labels in `M`;
* `Approximated W M`: the clause of `MomentumFromLower.lean`, for the same `M`.

`NullFromLower` says that the two give the same beside words of all labels, smeared and at points. It is Schedule generation, Corollary 1 (b) (directory `overlap_adjoint_20261205`), for the value zero instead of a number. The notes use it in this way, for example for the conservation of the currents (Schedule symmetry, Lemma 1 (a)).

* **`v` is any label.** It need not be in `M`; only the labels beside it are.
* **The empty word** beside `v` is included, so `NullOn` contains that the field has mean value zero.
* **`M = ⊤`.** Then `NullOn` is the first half of the conclusion, and `Approximated` is trivial (`approximated_top`). There is content only for a proper `M`.
* **What it is not.** It is a closed statement: no lattice, no Hilbert space. `Approximated` is the hard estimate (Schedule generation, Theorem 2 (a)), a hypothesis here, and has no proof in Lean. No step is finished by this.

**The argument.** Replace the fields beside `v` one after the other by combinations of words of `M` near their supports, with `(v,f)` among the outside fields. Each time one label fewer is outside `M`. This gives the smeared half. The functions `pointsOf W` are smooth
(`PointsFromWords`, proved, from the periods and the translation law), so a function whose integrals against all products of tests with disjoint supports vanish is zero at separated points. `PeriodicLaws` and `WordLaws` are used for this smoothness only.
-/

namespace TargetReconstruction
open Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **The field `v` is zero beside all words with labels in `M`**, smeared. The label `v` need not be in `M`. -/
def NullOn (W : Word V → ℂ) (M : Submodule ℂ V) (v : V) : Prop :=
  ∀ (u u' : Word V) (f : Test), LabelsIn M (u ++ u') → Disjoined (u ++ (v,f) :: u') → W (u ++ (v,f) :: u') = 0

/-- **Then it is zero beside all words**, smeared and at points. -/
def NullFromLower : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (p : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o p S → WordLaws W S →
    ∀ M : Submodule ℂ V, Approximated W M → ∀ v, NullOn W M v → NullOn W ⊤ v ∧ IsNull (pointsOf W) v

end
end TargetReconstruction
