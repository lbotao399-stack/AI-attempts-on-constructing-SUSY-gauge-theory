import MassLift.Units
import SelectedSector.FittedTrajectory
import SelectedSector.FixedChirality

/-! The real factor in #1628 on the fitted residual trajectory. The
extension at early cutoffs in MassLift.Units is never activated. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MassLift
variable {tr : Trajectory} {Z : ℕ → ℕ → ℝ}

theorem Mesh.spacing_half (M : Mesh) : M.spacing ≤ 1/2 := by
  rw [Mesh.spacing,one_div]
  exact (inv_le_inv₀ (by have := M.floor; positivity) (by norm_num)).mpr
    (by exact_mod_cast M.floor)

theorem Schedule.mass_bounds
    (B : Schedule atTop (fun _ : ℕ => (atTop : Filter ℕ)))
    (h : ∀ i, B.readings i)
    (cost : ∀ r, Tendsto (fun j => (B.mesh j).logCost r) atTop (𝓝 0)) (i N : ℕ) :
    0 < (B.trajectory h cost).m i N ∧
      (B.trajectory h cost).m i N ≤ (B.trajectory h cost).a N ∧
      (B.trajectory h cost).a N ≤ 1/2 :=
  ⟨(B.tuned i N).1,mul_le_of_le_one_right (B.mesh N).physical.1.le
    (B.mesh N).physical.2.2.2,(B.mesh N).spacing_half⟩

theorem exact_two_slots (i N : ℕ) (h : tr.m i N ≤ 1/2) :
    twoSlots tr i N = (1-tr.m i N)⁻¹ ∧
    1 ≤ twoSlots tr i N ∧ twoSlots tr i N ≤ 2 ∧
    twoSlots tr i N - 1 = tr.m i N * twoSlots tr i N := by
  have hm := tr.m_nonneg i N
  have hp : 0 < 1 - tr.m i N := by linarith
  rw [twoSlots,max_eq_right (by linarith : (1:ℝ)/2 ≤ 1-tr.m i N)]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [one_le_inv₀ hp]; linarith
  · rw [inv_le_iff_one_le_mul₀ hp]; linarith
  · field_simp

theorem Subpower.two_slots (h : Subpower tr Z) :
    Subpower tr (fun i N => twoSlots tr i N * Z i N) := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  refine ⟨2*C,fun i N => ?_⟩
  have hv := twoSlots_bound tr i N
  rw [Complex.norm_real,Real.norm_eq_abs] at hv
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hv (hC i N) (abs_nonneg _) (by norm_num)

theorem two_mass_fields (h : Subpower tr Z)
    (m : ∀ i N, tr.m i N ≤ 1/2) :
    ∃ S R : Renormalization tr, ExactFields S Z ∧
      ExactFields R (fun i N => (1-tr.m i N)⁻¹ * Z i N) ∧
      ∀ i N (V : Third), (1 - (tr.m i N:ℂ)) • R.ren i N V.val = S.ren i N V.val := by
  obtain ⟨S,hS⟩ := exactFields_iff.mpr h
  obtain ⟨R,hR⟩ := exactFields_iff.mpr h.two_slots
  have e : (fun i N => twoSlots tr i N * Z i N) =
      fun i N => (1-tr.m i N)⁻¹ * Z i N := by
    funext i N
    rw [(exact_two_slots i N (m i N)).1]
  rw [e] at hR
  refine ⟨S,R,hS,hR,fun i N V => ?_⟩
  have hp : (1:ℂ) - tr.m i N ≠ 0 := by
    exact_mod_cast (by linarith only [m i N] : (1:ℝ) - tr.m i N ≠ 0)
  rw [hS.bilinear,hR.bilinear,Finsupp.smul_single,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,mul_inv_cancel_left₀ hp]

#print axioms XuGap.SelectedSector.Mesh.spacing_half
#print axioms XuGap.SelectedSector.Schedule.mass_bounds
#print axioms XuGap.SelectedSector.exact_two_slots
#print axioms XuGap.SelectedSector.Subpower.two_slots
#print axioms XuGap.SelectedSector.two_mass_fields
end XuGap.SelectedSector
