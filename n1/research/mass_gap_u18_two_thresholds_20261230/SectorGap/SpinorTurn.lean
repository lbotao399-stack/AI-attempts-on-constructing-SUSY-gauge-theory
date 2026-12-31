import SectorGap.SpinorKernel
import WardDag.Model
import GoT.Lib.Labels

/-!
# Two Lorentz shears in the original charge frame

Both shears are real. The alternating tensor in the comparison of the
two spin frames sends an upper shear to a subtraction in component zero,
and a lower shear to a subtraction in component one.
-/

noncomputable section
open Filter XuGap GoT GoT.Ward
open scoped InnerProductSpace ComplexConjugate Topology

namespace SectorGap.Charges

def shear (i : Fin 2) (t : ℝ) : SL2 :=
  if i = 0 then ⟨!![1,t; 0,1],by simp [Matrix.det_fin_two]⟩
  else ⟨!![1,0; t,1],by simp [Matrix.det_fin_two]⟩

theorem shear_zero (i : Fin 2) : shear i 0 = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [shear]

theorem shear_cont (i : Fin 2) : Continuous (shear i) := by
  fin_cases i <;> simp [shear] <;>
    refine Continuous.subtype_mk (continuous_matrix fun j k => ?_) _ <;>
    fin_cases j <;> fin_cases k <;> simp <;> fun_prop

variable {T : Theory} (M : Model T)

def tilt (i : Fin 2) (v : M.J.resolution.smooth) (t : ℝ) : M.J.resolution.smooth :=
  ⟨T.U.lor (shear i t)⁻¹ v,
    M.smooth.ge (PoincareRep.lor_mem (M.smooth.le v.property) _)⟩

theorem tilt_lim (i : Fin 2) (v : M.J.resolution.smooth) :
    Tendsto (fun t => (tilt M i v t : T.H)) (𝓝[>] (0 : ℝ)) (𝓝 (v : T.H)) := by
  have rev (t : ℝ) : (shear i t)⁻¹ = shear i (-t) := by
    apply inv_eq_of_mul_eq_one_right
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [shear,Matrix.mul_apply,Fin.sum_univ_two]
  have c : Continuous (fun t => (shear i t)⁻¹) := by
    simp_rw [rev]
    exact (shear_cont i).comp continuous_neg
  have p := ((T.U.lor_continuous (v : T.H)).comp c).continuousAt (x := (0 : ℝ))
  simp only [ContinuousAt,Function.comp_def,shear_zero,inv_one,map_one] at p
  exact p.mono_left nhdsWithin_le_nhds

private theorem qb (h : SYM T) (B : SL2) (i : Fin 2) (v : T.U.smooth) :
    T.U.lor B (T.Qb i v) =
      ∑ j, conj ((B⁻¹).1 i j) • (T.Qb j (GoT.lo T B v) : T.H) := by
  have e := DFunLike.congr_fun (GoT.lo_Qb h B i) v
  simp only [Module.End.mul_apply,LinearMap.sum_apply,LinearMap.smul_apply] at e
  exact (congrArg Subtype.val e).trans (by simp)

theorem shear_action (h : SYM T) (z : Fin 2 → ℂ) (v : M.J.resolution.smooth)
    (i : Fin 2) (t : ℝ) :
    T.U.lor (shear i t)⁻¹ (direction M.Z.fields.susy z v) =
      (direction M.Z.fields.susy z (tilt M i v t) : T.H) -
      (t : ℂ) • (axis M.Z.fields.susy i (z (1-i)) (tilt M i v t) : T.H) := by
  let u : T.U.smooth := ⟨v,M.smooth ▸ v.property⟩
  let w := GoT.lo T (shear i t)⁻¹ u
  have q (j : Fin 2) : T.U.lor (shear i t)⁻¹ (T.Q j u) =
      ∑ k, (shear i t).1 j k • (T.Q k w : T.H) := by
    simpa only [inv_inv] using h.charge_lor (shear i t)⁻¹ j u
  have b (j : Fin 2) : T.U.lor (shear i t)⁻¹ (T.Qb j u) =
      ∑ k, conj ((shear i t).1 j k) • (T.Qb k w : T.H) := by
    simpa only [inv_inv] using qb h (shear i t)⁻¹ j u
  simp only [direction,axis,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,M.Q _ v u rfl,M.bar _ v u rfl,M.Q _ (tilt M i v t) w rfl,
    M.bar _ (tilt M i v t) w rfl,Fin.sum_univ_two,map_add,map_smul,q,b]
  fin_cases i <;> simp [shear,GoT.eps] <;> module

theorem adjacent (h : SYM T) {z : Fin 2 → ℂ} {v : M.J.resolution.smooth}
    (hv : direction M.Z.fields.susy z v = 0) (i : Fin 2) :
    axis M.Z.fields.susy i (z (1-i)) v = 0 := by
  apply kernel_turn _ hv _ _ (tilt M i v) (tilt_lim M i v)
  intro t _
  have e := shear_action M h z v i t
  rw [hv,Submodule.coe_zero,map_zero] at e
  exact Subtype.ext (sub_eq_zero.mp e.symm)

theorem full_kernel (h : SYM T) {z : Fin 2 → ℂ} (hz : z ≠ 0)
    {v : M.J.resolution.smooth} (hv : direction M.Z.fields.susy z v = 0)
    (i : Fin 2) : M.Z.fields.susy.Q i v = 0 ∧ M.Z.fields.susy.bar i v = 0 := by
  let G := M.Z.fields.susy
  have a : axis G 0 (z 1) v = 0 := adjacent M h hv 0
  have b : axis G 1 (z 0) v = 0 := adjacent M h hv 1
  change axis G 0 (z 0) v + axis G 1 (z 1) v = 0 at hv
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := fun e => hz (funext fun j => by fin_cases j; exact h0; exact e)
    simp [h0,axis] at hv
    fin_cases i
    · exact axis_zero G h1 a
    · exact axis_zero G h1 hv
  · have k := axis_zero G h0 b
    have one : axis G 1 (z 1) v = 0 := by simp [axis,k.1,k.2]
    rw [one,add_zero] at hv
    fin_cases i
    · exact axis_zero G h0 hv
    · exact k

end SectorGap.Charges

#print axioms SectorGap.Charges.tilt_lim
#print axioms SectorGap.Charges.shear_action
#print axioms SectorGap.Charges.adjacent
#print axioms SectorGap.Charges.full_kernel
