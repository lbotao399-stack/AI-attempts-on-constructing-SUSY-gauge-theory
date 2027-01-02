import Su2Construction.TorusMirror

/-! Adapted from n1/research/lattice_moves_20261230/LatticeMove/ReflectField.lean
at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae (Hope7Happiness,
Claude Opus 5.6). Only the finite identities are needed. This file
does not import any reconstruction or mass-gap theorem. -/
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory
noncomputable section
namespace XuGap.Su2Construction.Torus

set_option maxHeartbeats 1500000

variable {n : ℕ} [NeZero n]

/-! ## The gauge weight -/

theorem plaq_other {μ ρ σ : Fin 4} (h : ρ ≠ μ) (h' : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x ρ σ = plaq U (rsite μ x) ρ σ := by
  simp only [plaq, rcfg_other h, rcfg_other h', rsite_step h, rsite_step h']

theorem step_comm (x : Site n) (μ ν : Fin 4) : advance (advance x μ) ν = advance (advance x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [advance]

theorem retreat_step {μ ν : Fin 4} (x : Site n) : advance (retreat x μ) ν = retreat (advance x ν) μ := by
  rw [← retreat_advance (advance (retreat x μ) ν) μ, step_comm, advance_retreat]

/-- A plaquette with one side along the axis goes to a conjugate of the inverse of its mirror image. -/
theorem plaq_self {μ σ : Fin 4} (h : σ ≠ μ) (U : Config n) (x : Site n) :
    plaq (rcfg μ U) x μ σ = (U (retreat (rsite μ x) μ, μ))⁻¹ * (plaq U (retreat (rsite μ x) μ) μ σ)⁻¹ *
      (U (retreat (rsite μ x) μ, μ))⁻¹⁻¹ := by
  simp only [plaq, rcfg_self, rcfg_other h, rsite_step h, rsite_step_self, ← retreat_step, advance_retreat]
  group

/-- One plane of the gauge weight. -/
def planeWeight (β : ℝ) (U : Config n) (ρ σ : Fin 4) : ℝ := ∏ x : Site n, plaquetteWeight β (fundamental (plaq U x ρ σ))

def rsiteE (μ : Fin 4) : Site n ≃ Site n := ⟨rsite μ, rsite μ, rsite_rsite μ, rsite_rsite μ⟩
def backE (μ : Fin 4) : Site n ≃ Site n :=
  ⟨fun x => retreat x μ, fun x => advance x μ, fun x => advance_retreat x μ, fun x => retreat_advance x μ⟩

theorem plane_self {μ σ : Fin 4} (h : σ ≠ μ) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) μ σ = planeWeight β U μ σ := by
  unfold planeWeight
  simp only [plaq_self h, weight_conj, weight_inv]
  exact Equiv.prod_comp ((rsiteE μ).trans (backE μ)) fun x => plaquetteWeight β (fundamental (plaq U x μ σ))

theorem plane_swap (β : ℝ) (U : Config n) (ρ σ : Fin 4) : planeWeight β U σ ρ = planeWeight β U ρ σ := by
  unfold planeWeight
  exact Finset.prod_congr rfl fun x _ => by rw [plaq_swap, weight_inv]

theorem plane_rcfg {ρ σ : Fin 4} (hne : ρ ≠ σ) (μ : Fin 4) (β : ℝ) (U : Config n) :
    planeWeight β (rcfg μ U) ρ σ = planeWeight β U ρ σ := by
  by_cases h : ρ = μ
  · subst h; exact plane_self hne.symm β U
  by_cases h' : σ = μ
  · subst h'; rw [plane_swap, plane_self h, plane_swap]
  · unfold planeWeight
    simp only [plaq_other h h']
    exact Equiv.prod_comp (rsiteE μ) fun x => plaquetteWeight β (fundamental (plaq U x ρ σ))

theorem density_eq (β : ℝ) (U : Config n) :
    gaugeDensity β U = ∏ ρ : Fin 4, ∏ σ : Fin 4, if ρ < σ then planeWeight β U ρ σ else 1 := by
  unfold gaugeDensity planeWeight
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plaquette_eq]
  · simp only [if_neg h, Finset.prod_const_one]

theorem density_rcfg (μ : Fin 4) (β : ℝ) (U : Config n) : gaugeDensity β (rcfg μ U) = gaugeDensity β U := by
  rw [density_eq, density_eq]
  refine Finset.prod_congr rfl fun ρ _ => Finset.prod_congr rfl fun σ _ => ?_
  by_cases h : ρ < σ
  · simp only [if_pos h, plane_rcfg h.ne]
  · simp only [if_neg h]

/-! ## The integral -/

/-- The permutation of the links. -/
def rlink (μ : Fin 4) : Link n ≃ Link n where
  toFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  invFun l := if l.2 = μ then (retreat (rsite μ l.1) μ, l.2) else (rsite μ l.1, l.2)
  left_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]
  right_inv l := by
    by_cases h : l.2 = μ
    · simp only [h, if_true, rsite_back_self, rsite_rsite, retreat_advance]; rw [← h]
    · simp [h, rsite_rsite]

theorem integral_rcfg (μ : Fin 4) (F : Config n → ℂ) :
    ∫ U, F (rcfg μ U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  rw [← integral_flip μ F, ← Move.integral_links (rlink μ) fun U => F fun l => if l.2 = μ then (U l)⁻¹ else U l]
  congr 1
  funext U
  congr 1
  funext l
  by_cases h : l.2 = μ
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_true]
  · simp only [rcfg, rlink, Equiv.coe_fn_mk, h, if_false]

end XuGap.Su2Construction.Torus
