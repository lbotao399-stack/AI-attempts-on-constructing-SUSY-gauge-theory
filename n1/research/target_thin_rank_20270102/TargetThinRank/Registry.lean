import TargetThinRank.Profile
import TargetThinNull.Columns

/-! Register the scale and the test linearly on the original parameter space. This clause involves no unknown limiting null space. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : I → Experiment X.R E}
variable {ν : ℕ} {U C : ℕ × ℕ → Fin ν → E} {P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ}
    {L : ℕ × ℕ → E ≃L[ℂ] E} {B : ℝ}
variable {J J₀ : Type} [Fintype J₀] {b : Module.Basis J₀ ℂ E}
    {ρ : ℕ → E ≃ₗ[ℂ] E} {D : ℕ → J → Block I} {F₀ : J → E →L[ℂ] ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {S' : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P' : Word V → Prop} {L' : List (Word V)}
variable {B₀ I₀ : Type} [NormedAddCommGroup B₀] [NormedSpace ℂ B₀]
  {u : I₀ → B₀} {δ A Q M w : ℝ} {v : V} {f : Test} {P₀ : E →ₗ[ℂ] B₀}

def registered (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (S' : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (L : List (Word V)) (P : Word V → Prop) (v : V) (f : Test)
    (u : I₀ → B₀) (P₀ : E →ₗ[ℂ] B₀) (T : I → Experiment X.R E)
    (r : E ≃ₗ[ℂ] E) (w A M Q δ : ℝ) : Prop :=
  ∃ (l : ℕ) (χ : Fin l → Space → ℂ) (g : Fin l → Test)
    (b : Fin l → ℕ) (D : ∀ j, Fin (b j) → SumOf V) (a : ∀ j, B₀ →ₗ[ℂ] Fin (b j) → ℂ),
    (l : ℝ) ≤ A * M ^ (4 : ℝ) ∧
    (∀ j x, g j x = χ j x * f x) ∧ (∀ x, f x ≠ 0 → ∑ j, χ j x = 1) ∧
    ∀ j, (∀ i, legal L (D j i)) ∧
      let F := fun y => combination (a j y) (D j)
      let κ := price M w Q
      let R := gain M w A Q
      (∀ i, ∃ y, ‖y‖ ≤ δ ∧ testColumn X c β φ ψ S o S' σ W' L P (F (u i + y)) κ) ∧
      (∀ x, profile T π σ x o W' L P (F (P₀ (r x)))) ∧
      (∃ y, ‖y‖ ≤ Q * R ∧ testColumn X c β φ ψ S o S' σ W' L P
        (piece v (g j) ++ TargetThinQuotient.scale (-1) (F y)) (κ * R))


theorem registered_columns (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν) {q : ℕ}
    (h : registered X c β φ ψ π σ S o S' W' L' P' v f u P₀ T (ρ q) w A M Q δ) :
    columns X c β φ ψ π σ S o S' W' L' P' v f u P₀
      (transported ρ (nullSpace W₀ T) q) w A M Q δ := by
  obtain ⟨l,χ,g,b',D',a',cnt,hg,part,k⟩ := h
  refine ⟨l,χ,g,b',D',a',cnt,hg,part,fun j => ?_⟩
  obtain ⟨leg,hf,hn,hr⟩ := k j
  refine ⟨leg,hf,?_,hr⟩
  rintro x ⟨y,hy,rfl⟩
  exact equation_of_profile hc hp hN a hS hW grow pos tri err src sh free hy (hn y)

end
end TargetThinRank

#print axioms TargetThinRank.registered
#print axioms TargetThinRank.registered_columns
