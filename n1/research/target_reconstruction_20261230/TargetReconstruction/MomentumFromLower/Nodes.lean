import TargetReconstruction.Statements.MomentumFromLower
import TargetReconstruction.Words.Nodes

/-!
# The translation law for all labels: the nodes of the proof

* `MoveNode`: the sum of the derivatives of all fields of a word is zero.
* `FluxNode`: for labels in `M` the flux around a word is the sum of the derivatives of its fields.
* `PassNode`: the passage to all labels by `Approximated`.
-/

namespace TargetReconstruction.Lower
open Filter Paper TargetReconstruction TargetReconstruction.Words
open scoped Topology
noncomputable section

variable {V : Type}

/-- The words with a derivative on one field, for each field of the word. -/
def moves (σ : Fin 4) : Word V → List (Word V)
  | [] => []
  | (v,f) :: w => ((v, der σ f) :: w) :: (moves σ w).map ((v,f) :: ·)

/-- The derivative of a translation of all fields is zero. -/
def MoveLaw (W : Word V → ℂ) : Prop := ∀ (σ : Fin 4) (w : Word V), Disjoined w → ((moves σ w).map W).sum = 0

/-- `χ` is one near the fields of `w`, and its support does not meet those of `u`. -/
structure Around (χ : Test) (w u : Word V) : Prop where
  compact : HasCompactSupport χ
  one : ∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ᶠ x' in 𝓝 x, χ x' = 1
  off : ∀ e ∈ u, Disjoint (tsupport χ) (tsupport e.2)

/-- The flux through the shell of `χ`. -/
def flux (W : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V) (σ : Fin 4) (χ : Test) (w : Word V) : ℂ := ∑ μ, W ((Θ μ σ, der μ χ) :: w)

variable [AddCommGroup V] [Module ℂ V]

/-- `MomentumOn` with the labels `Θ` fixed. -/
def FluxOn (W : Word V → ℂ) (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V) : Prop :=
  ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4), LabelsIn M (u ++ (v,f) :: u') → Disjoined (u ++ (v,f) :: u') → Around χ [(v,f)] (u ++ u') →
    flux W Θ σ χ (u ++ (v,f) :: u') = W (u ++ (v, der σ f) :: u')

/-- The same around a word `w`. If `w` is empty the flux is zero. -/
def WordFlux (W : Word V → ℂ) (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V) : Prop :=
  ∀ (u w u' : Word V) (χ : Test) (σ : Fin 4), LabelsIn M (u ++ w ++ u') → Disjoined (u ++ w ++ u') → Around χ w (u ++ u') →
    flux W Θ σ χ (u ++ w ++ u') = ((moves σ w).map fun x => W (u ++ x ++ u')).sum

def MoveNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S →
    (∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))) → MoveLaw W

def FluxNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V), SmearedLaws W → MoveLaw W → FluxOn W M Θ → WordFlux W M Θ

def PassNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V), MoveLaw W → WordFlux W M Θ → Approximated W M → FluxOn W ⊤ Θ

theorem compose (law : LawNode) (move : MoveNode) (flx : FluxNode) (pass : PassNode) : MomentumFromLower := by
  intro V _ _ o W d S p lim M hM hA
  obtain ⟨Θ, h⟩ := hM
  have m := move V o W d S p lim
  have hf : FluxOn W M Θ := fun u u' v f χ σ hl hd ha => h u u' v f χ σ hl hd ha.compact (by simpa using ha.one) ha.off
  have ht := pass V W M Θ m (flx V W M Θ (law V o W d S p lim).1 m hf) hA
  exact ⟨Θ, fun u u' v f χ σ hd hc h1 ho => ht u u' v f χ σ (by simp [LabelsIn]) hd ⟨hc, by simpa using h1, ho⟩⟩

end
end TargetReconstruction.Lower
