import TargetThinRank.Selection
import TargetThinNull.Equation

/-! The list and its target coefficients are fixed before choosing a spectator. The representative experiment may depend on it. -/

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

def profile (T : I → Experiment X.R E) (π : X.R →ₗ[ℂ] V) (σ : V → X.R) (v : E)
    (o : Ops V) (W' : Word V → ℂ) (L' : List (Word V)) (P' : Word V → Prop)
    (R : SumOf V) : Prop :=
  ∃ (Y : SumOf V) (l : ℕ) (D' : Fin l → SumOf X.R) (a' : Fin l → ℂ),
    uses P' Y ∧ equal W' (thetaPlus o) L' R (Y ++ imageRow π (combination a' D')) ∧
    ∀ q : Word V, Disjoined q →
      (∀ t ∈ imageRow π (combination a' D'), Disjoined (t.2 ++ q)) →
        ∃ (i : I) (F : E →ₗ[ℂ] (Fin l → ℂ)),
          (T i).spectator = q.map (fun e => (σ e.1,e.2)) ∧ F v = a' ∧
          ∀ x, row (T i) x = combination (F x) D'

theorem equation_of_profile (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν)
    {v : E} (hv : v ∈ nullSpace W₀ T) {R : SumOf V}
    (h : profile T π σ v o W' L' P' R) :
    equation X c β φ ψ π σ o W' L' P' R := by
  obtain ⟨Y,l,D',a',p',eq,g⟩ := h
  refine ⟨Y,l,D',a',p',eq,?_⟩
  intro q dq dq'
  obtain ⟨i,F,hs,ha,r⟩ := g q dq dq'
  rw [← hs,← ha]
  exact cluster_from_row hc hp hN a hS hW grow pos tri err src sh free i r hv

end
end TargetThinRank

#print axioms TargetThinRank.profile
#print axioms TargetThinRank.equation_of_profile
