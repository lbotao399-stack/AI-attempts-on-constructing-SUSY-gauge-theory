import XuGap.ActualCommonRNU18Registry
import XuGap.WardAdjoint

/-! Two countable lists of external word readings suffice even for unbounded operators.
Only density in Hilbert norm and the common adjoint domain enter. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (w : ℕ → D)
    (dense : Dense (↑(Submodule.span ℂ (range fun i => (w i : H))) : Set H))

include dense in
theorem total_ext (x y : D) (h : ∀ i, ⟪w i,x⟫_ℂ = ⟪w i,y⟫_ℂ) : x = y := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply dense.eq_zero_of_inner_right (𝕜 := ℂ)
  rintro ⟨z,hz⟩
  change ⟪z,(x:H)-(y:H)⟫_ℂ = 0
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [inner_sub_right,sub_eq_zero]
    exact h i
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
  | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]

include dense in
theorem total_operator_ext {X X' Y Y' : Module.End ℂ D}
    (hx : CoreAdjoint X X') (hy : CoreAdjoint Y Y')
    (h : ∀ i j, ⟪w i,X (w j)⟫_ℂ = ⟪w i,Y (w j)⟫_ℂ) : X = Y := by
  have eq (j) : X (w j) = Y (w j) := total_ext w dense _ _ (fun i => h i j)
  have back (u) : X' u = Y' u := by
    apply total_ext w dense
    intro j
    rw [← hx,← hy,eq]
  apply LinearMap.ext
  intro v
  apply total_ext w dense
  intro i
  rw [← inner_conj_symm (w i) (X v),← inner_conj_symm (w i) (Y v),hx,hy,back]

variable [CompleteSpace H] {W Λ : Type} [AddCommGroup W] [Module ℂ W]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H} (G : ActualRNU18Registry J W Λ)

def registryWord (n : ℕ) : J.resolution.smooth := G.sector.fields.word (G.w n)

theorem registry_total : Dense (↑(Submodule.span ℂ (range fun i =>
    (registryWord G i : H))) : Set H) := G.hDense

#print axioms XuGap.NativeSchwartz.total_ext
#print axioms XuGap.NativeSchwartz.total_operator_ext
#print axioms XuGap.NativeSchwartz.registryWord
#print axioms XuGap.NativeSchwartz.registry_total
end XuGap.NativeSchwartz
