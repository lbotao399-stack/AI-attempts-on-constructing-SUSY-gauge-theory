import TargetThinNull.Board
import TargetThinNull.Top

/-! Use all the fitted equations in the original parameter space. No projected ranks or distances are part of this test. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P : Word V → Prop} {L : List (Word V)}
variable {B I J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {u : I → B} {z : J → B} {δ A Q M w : ℝ} {v : V} {f : Test} {U : Set Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Submodule ℂ E} {Y : ℕ → Submodule ℂ E} {P₀ : E →ₗ[ℂ] B}

def columns (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (L : List (Word V)) (P : Word V → Prop) (v : V) (f : Test)
    (u : I → B) (P₀ : E →ₗ[ℂ] B) (K : Submodule ℂ E) (w A M Q δ : ℝ) : Prop :=
  ∃ (l : ℕ) (χ : Fin l → Space → ℂ) (g : Fin l → Test)
    (b : Fin l → ℕ) (D : ∀ j, Fin (b j) → SumOf V) (a : ∀ j, B →ₗ[ℂ] Fin (b j) → ℂ),
    (l : ℝ) ≤ A * M ^ (4 : ℝ) ∧
    (∀ j x, g j x = χ j x * f x) ∧ (∀ x, f x ≠ 0 → ∑ j, χ j x = 1) ∧
    ∀ j, (∀ i, legal L (D j i)) ∧
      let F := fun y => combination (a j y) (D j)
      let κ := price M w Q
      let R := gain M w A Q
      (∀ i, ∃ y, ‖y‖ ≤ δ ∧ testColumn X c β φ ψ S o T σ W' L P (F (u i + y)) κ) ∧
      (∀ x ∈ K, equation X c β φ ψ π σ o W' L P (F (P₀ x))) ∧
      (∃ y, ‖y‖ ≤ Q * R ∧ testColumn X c β φ ψ S o T σ W' L P
        (piece v (g j) ++ TargetThinQuotient.scale (-1) (F y)) (κ * R))

theorem use_columns {K : Submodule ℂ E} {e : ℝ} {t : J → E}
    (h : columns X c β φ ψ π σ S o T W' L P v f u P₀ K w A M Q δ)
    (p : ∀ j, t j ∈ K ∧ ‖P₀ (t j) - z j‖ ≤ e) :
    board X c β φ ψ π σ S o T W' L P v f u z w A M Q (max δ e) := by
  obtain ⟨l,χ,g,b,D,a,cnt,hg,part,k⟩ := h
  refine ⟨l,χ,g,b,D,a,cnt,hg,part,fun j => ?_⟩
  obtain ⟨leg,hf,hn,hr⟩ := k j
  refine ⟨leg,?_,?_,hr⟩
  · intro i
    obtain ⟨y,r,s⟩ := hf i
    exact ⟨y,r.trans (le_max_left ..),s⟩
  · intro i
    refine ⟨P₀ (t i) - z i,(p i).2.trans (le_max_right ..),?_⟩
    rw [add_sub_cancel]
    exact hn _ (p i).1

end
end TargetThinNull

#print axioms TargetThinNull.columns
#print axioms TargetThinNull.use_columns
