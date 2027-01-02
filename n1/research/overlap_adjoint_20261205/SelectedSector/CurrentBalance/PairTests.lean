import LatticeDag.Bounds

/-! Extract the original Schwartz seminorms from two test functions. The complex scale is applied to the test, independent of the label convention. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

open LatticeDag.Compact

theorem pair_smul (h : Conventions D) (i N : ℕ) (V W : Label) (f g : Test) (b : ℂ) :
    wordVal D.R D.z i N [(V,b • f),(W,b • g)] =
      b^2 * wordVal D.R D.z i N [(V,f),(W,g)] := by
  have eq : wordObs D.R D.z i N [(V,b • f),(W,b • g)] =
      b^2 • wordObs D.R D.z i N [(V,f),(W,g)] := by
    funext U
    simp only [wordObs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      smear_smul_right,h.linear i N V |>.map_smul,h.linear i N W |>.map_smul,
      Algebra.algebraMap_eq_smul_one,Pi.smul_apply,smul_eq_mul,← smul_smul,pow_two]
    rw [←smul_sub,←smul_sub,smul_mul_assoc,mul_smul_comm]
  rw [wordVal,eq,expect_smul]
  rfl

theorem test_shrink {b : ℝ} (h : 0 < b) {f : Test} {j : ℕ}
    (m : SchwartzMap.seminorm ℂ 0 j f ≤ b) :
    SchwartzMap.seminorm ℂ 0 j ((b:ℂ)⁻¹ • f) ≤ 1 := by
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    inv_mul_le_iff₀ h,mul_one]
  exact m

theorem test_sub (f : Test) (z : ℂ) : tsupport (z • f : Test) ⊆ tsupport f :=
  tsupport_smul_subset_right (fun _ => z) f

#print axioms XuGap.SelectedSector.pair_smul
#print axioms XuGap.SelectedSector.test_shrink
#print axioms XuGap.SelectedSector.test_sub
end XuGap.SelectedSector
