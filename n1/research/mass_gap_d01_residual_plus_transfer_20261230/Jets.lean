import MassLift.Potential

/-! A free test configuration reproduces the spin and curvature values at a point. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff

def firstJet (Φ : Smooth) : Smooth where
  A := fun ν => slope (flux Φ) ν
  A_smooth _ := ContinuousLinearMap.contDiff _
  size := Φ.size
  ψ k α _ := Φ.ψ k α 0
  ψ_smooth _ _ := contDiff_const

theorem jet_free (Φ : Smooth) : (firstJet Φ).Free where
  radial := slope_radial Φ
  maxwell ν x := by
    simp only [firstJet,slope_partial]
    simp [partialD]
  dirac k α x := by
    simp [firstJet,partialD]

theorem jet_curvature (Φ : Smooth) (μ ν : Fin 4) (a : Fin 3) :
    (firstJet Φ).curvature μ ν 0 a = Φ.curvature μ ν 0 a := by
  have p (i : Fin 4) : (firstJet Φ).pot i 0 = 0 := by
    ext b
    simp [Smooth.pot,firstJet]
  rw [Smooth.curvature,partial_pot,partial_pot,p,p,← flux_value]
  simp only [firstJet,slope_partial,Pi.add_apply,Pi.sub_apply]
  have h : cross 0 0 = 0 := by ext i; fin_cases i <;> simp [cross]
  rw [h,Pi.zero_apply,add_zero]
  change (((2:ℝ)⁻¹ * flux Φ μ ν a : ℝ) : ℂ) -
    (((2:ℝ)⁻¹ * flux Φ ν μ a : ℝ) : ℂ) = _
  rw [flux_flip Φ μ ν]
  push_cast
  ring

theorem jet_letter (Φ : Smooth) (x : Letter) (h : x.weight ≤ 4) (a : Fin 3) :
    (firstJet Φ).value (FreeAlgebra.ι ℂ (x,a)) = Φ.value (FreeAlgebra.ι ℂ (x,a)) := by
  simp only [Smooth.value, FreeAlgebra.lift_ι_apply]
  cases x with
  | curv ds μ ν =>
    simp only [Letter.weight] at h
    have he : ds = [] := List.length_eq_zero_iff.1 (by omega)
    subst ds
    change algebraMap ℂ _ ((firstJet Φ).curvature μ ν 0 a) = _
    rw [jet_curvature]
    rfl
  | gluino ds α =>
    simp only [Letter.weight] at h
    have he : ds = [] := List.length_eq_zero_iff.1 (by omega)
    subst ds
    rfl

#print axioms MassLift.firstJet
#print axioms MassLift.jet_free
#print axioms MassLift.jet_curvature
#print axioms MassLift.jet_letter

end MassLift
end
