import ChargeLimit.MinorSums
import ChargeLimit.MinorVector
import ChargeLimit.PlaquetteCoordinates
import ChargeLimit.PlaquetteReverse

/-! The full color vector of a field-strength insertion has norm at
most one thousandth on the Wilson support. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def strengthVec (x : Lattice N) (U : GaugeField (N*2)) (i j α : Fin 4) :=
  embed (fun a => (x,α,a)) (fieldStrength U x i j)

lemma color_inj (x : Lattice N) (α : Fin 4) :
    Function.Injective (fun a : Fin 3 => (x,α,a)) :=
  fun _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2

lemma strength_exact (x : Lattice N) (U : GaugeField (N*2)) (i j α : Fin 4) :
    field N (strengthVec x U i j α) = latticeField x U (.strength i j α) :=
  embed_field (color_inj x α) (fieldStrength U x i j)

lemma strength_sq (x : Lattice N) (U : GaugeField (N*2)) (i j α : Fin 4) :
    ‖strengthVec x U i j α‖^2 = Contact.energy (plaquette U (fineSite x) i j) := by
  rw [strengthVec,embed_sq (color_inj x α),← Plaquette.component_sq]
  simp only [fieldStrength,Plaquette.component_formula,Complex.norm_real,Real.norm_eq_abs,
    sq_abs]

theorem strength_priced {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (x : Lattice N) (i j α : Fin 4) :
    Cover (latticeField x U (.strength i j α)) (ρ * (1/1000)) ρ := by
  by_cases h : i = j
  · rw [h,Finite.lattice_diagonal]
    exact Cover.zero.mono (by positivity)
  rw [← strength_exact]
  apply (Cover.priced _).mono
  apply mul_le_mul_of_nonneg_left _ hρ
  apply le_of_sq_le_sq _ (by norm_num)
  rw [strength_sq]
  exact (energy_upper _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (wilson_small hc hu _ _ _ h) 2)

theorem strength_cover (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (x : Lattice N) (i j α : Fin 4) :
    Cover (latticeField x U (.strength i j α)) (1/1000) := by
  simpa only [one_mul] using strength_priced zero_le_one hc hu x i j α

end ChargeLimit.Minor
