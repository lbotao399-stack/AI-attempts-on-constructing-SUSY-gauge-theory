import SelectedSector.OddProbe
import Mathlib.Data.Complex.FiniteDimensional

/-! The four real generators are independent. Their evaluation on
a single odd vector is a real-linear injection into the orthogonal
complement of the vacuum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)
variable (hd : 0 < d) (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    {u : WeylPair} (hu : u ≠ 0)

def realEvaluation (v : S.resolution.smooth) : WeylPair →ₗ[ℝ] S.resolution.smooth where
  toFun u := (hermitian Z u).act v
  map_add' u w := by
    simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,
      map_add,Pi.add_apply,add_smul,LinearMap.add_apply]
    abel
  map_smul' a u := by
    change (hermitian Z (a • u)).act v = a • (hermitian Z u).act v
    rw [←Complex.coe_smul,←Complex.coe_smul]
    have hc : conj ((a:ℂ) • u) = (a:ℂ) • conj u := by
      funext i
      change conj ((a:ℂ) * u i) = (a:ℂ) * conj (u i)
      rw [map_mul,Complex.conj_ofReal]
    simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,hc,
      Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_add,map_smulₛₗ,Complex.conj_ofReal,smul_eq_mul,mul_smul]

theorem real_vacuum (u : WeylPair) (v : S.resolution.smooth) :
    ⟪(Z.fields.vacuum:H),(realEvaluation Z v u:H)⟫_ℂ = 0 := by
  change ⟪(Z.fields.vacuum:H),((hermitian Z u).back v:H)⟫_ℂ = 0
  rw [←(hermitian Z u).formal,vacuum_charge,Submodule.coe_zero,inner_zero_left]

include hd hm in
theorem real_rank (v : S.resolution.smooth) (hv : Z.fields.grade.core v = -v) (hn : v ≠ 0) :
    Module.finrank ℝ (LinearMap.range (realEvaluation Z v)) = 4 := by
  have h : Function.Injective (realEvaluation Z v) := odd_separates Z hd hm v hv hn
  rw [LinearMap.finrank_range_of_inj h]
  simp [WeylPair,Module.finrank_pi,Module.finrank_pi_fintype,Complex.finrank_real_complex]

include hm in
theorem odd_bound (v : S.resolution.smooth) (hv : Z.fields.grade.core v = -v)
    (u : WeylPair) :
    spinRay u 0 * d^2 * ‖v‖^4 ≤
      ‖realEvaluation Z v u‖^2 * (⟪v,Z.fields.susy.P 0 v⟫_ℂ).re := by
  by_cases he : u = 0
  · simp [he,spinRay_time]
  have h := charge_floor Z hm he v
  rw [odd_ground Z v hv,sub_zero] at h
  exact h

#print axioms XuGap.SelectedSector.realEvaluation
#print axioms XuGap.SelectedSector.real_vacuum
#print axioms XuGap.SelectedSector.real_rank
#print axioms XuGap.SelectedSector.odd_bound
end XuGap.SelectedSector
