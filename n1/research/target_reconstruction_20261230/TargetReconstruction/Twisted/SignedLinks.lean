import TargetReconstruction.Statements.AuxiliaryTwistSplit
import TargetReconstruction.Auxiliary.HeatSplit

/-! The spin blocks of the signed Wilson operator after moving the temporal seam. -/

namespace TargetReconstruction.Step05.SignedLinks
open Paper Matrix HeatLinks
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ+} (f : Fin 4 → Bool)

def op (U : F N) : FieldOp N := onSpin gammaFive * signedMoved f (fermionLinks U)

/-- Cancels the old edge sign precisely on the periodic axes. -/
def link (U : F N) (d : Fin 4) (x : Site N) (a : Fin 3) (y : Site N) (b : Fin 3) : ℂ :=
  (if f d then 1 else if d = 3 then cut (y 3) else cut (x d)) * edge U d x a y b

lemma real_link (U : F N) (d x a y b) : conj (link f U d x a y b) = link f U d x a y b := by
  rw [link,map_mul,HeatSplit.real_edge]
  unfold cut; split_ifs <;> simp

private def ρ (x : Site N) : ℂ := if f 3 then cut (x 3) else 1

private def part (x : Site N) (a : Fin 3) (y : Site N) (b : Fin 3) : FieldOp N →ₗ[ℝ] Spin where
  toFun A := (ρ f x * ρ f y) • block A x a y b
  map_add' A B := by
    change _ • (block A x a y b + block B x a y b) = _
    rw [smul_add]
  map_smul' r A := by
    change _ • (r • block A x a y b) = r • _
    rw [smul_comm]

private lemma part_left (x : Site N) (a y b) (S : Spin) (A : FieldOp N) :
    part f x a y b (onSpin S * A) = S * part f x a y b A := by
  simp only [part,LinearMap.coe_mk,AddHom.coe_mk,left,Matrix.mul_smul]

private lemma part_star (x : Site N) (a y b) (A : FieldOp N) :
    part f x a y b (star A) = (part f y b x a A)ᴴ := by
  have real (z : Site N) : star (ρ f z) = ρ f z := by unfold ρ cut; split_ifs <;> simp
  simp only [part,LinearMap.coe_mk,AddHom.coe_mk,adj,conjTranspose_smul,star_mul,real]

private lemma part_one (x : Site N) (a y b) :
    part f x a y b 1 = if x=y ∧ a=b then 1 else 0 := by
  have sq : ρ f x * ρ f x = 1 := by unfold ρ; split <;> simp [cut_sq]
  ext s t
  by_cases h : x=y
  · subst y; by_cases u : a=b <;> simp [part,block,Matrix.one_apply,sq,u]
  · simp [part,block,h]

private lemma part_hop (U : F N) (d : Fin 4) (x : Site N) (a y b) :
    part f x a y b (signedHopping f (fermionLinks U) d) = link f U d x a y b • (1 : Spin) := by
  ext s t
  change ρ f x * ρ f y * signedHopping f _ d (x,s,a) (y,t,b) = link f U d x a y b * _
  by_cases h : x + unitStep d = y
  · subst y
    have raw : signedHopping f (fermionLinks U) d (x,s,a) (x + unitStep d,t,b) =
        (if f d then cut (x d) else 1) * ((1 : Spin) s t * adjoint (fermionLinks U (x,d)) a b) := by
      cases u : f d <;> simp [signedHopping,u,hopping,periodicHopping,seam,cut]
    rw [raw,link,edge,if_pos rfl]
    by_cases hd : d=3
    · subst d
      cases u : f 3 <;> simp only [ρ,u,if_true,if_false,Bool.false_eq_true,one_mul]
      · rw [← mul_assoc,cut_sq,one_mul,mul_comm]
      · linear_combination (cut ((x + unitStep 3 : Site N) 3) * (1 : Spin) s t *
          adjoint (fermionLinks U (x,3)) a b) * cut_sq (x 3)
    · rw [if_neg hd,show ρ f (x + unitStep d) = ρ f x by simp [ρ,unitStep,Ne.symm hd],
        show ρ f x * ρ f x = 1 by unfold ρ; split <;> simp [cut_sq],one_mul]
      cases u : f d <;> simp only [if_true,if_false,Bool.false_eq_true,one_mul]
      · rw [← mul_assoc,cut_sq,one_mul,mul_comm]
      · ring
  · cases u : f d <;> simp [signedHopping,u,hopping,periodicHopping,link,edge,h]

private lemma moved_block (U : F N) (x : Site N) (a y b) :
    block (op f U) x a y b = part f x a y b (onSpin gammaFive * signedHermitian f (fermionLinks U)) := by
  unfold op signedMoved
  split_ifs with h
  · rw [← mul_assoc,← mul_assoc,Symmetries.spin_rowSign,mul_assoc (rowSign N)]
    ext s t
    simp only [part,LinearMap.coe_mk,AddHom.coe_mk,block,of_apply,Matrix.smul_apply,
      smul_eq_mul,rowSign,mul_diagonal,diagonal_mul,ρ,if_pos h,cut]
    ring
  · simp [part,ρ,h]

lemma blocks (U : F N) (x : Site N) (a y b) :
    block (op f U) x a y b = (if x=y ∧ a=b then (3:ℂ) • (1 : Spin) else 0) +
      ∑ d, band d (link f U d x a y b) (link f U d y b x a) := by
  rw [moved_block,signedHermitian,← mul_assoc,spin_mul,five_sq,spin_one,one_mul]
  simp only [map_add,map_neg,map_sum,map_sub,map_smul,part_one,part_left,part_star,part_hop,
    conjTranspose_smul,conjTranspose_one,Complex.star_def,real_link]
  let D := if x=y ∧ a=b then (1 : Spin) else 0
  have hd : (if x=y ∧ a=b then (3:ℂ) • (1 : Spin) else 0) = -D + ∑ _ : Fin 4, D := by
    unfold D; ext s t; rw [Matrix.add_apply,Matrix.sum_apply]; split <;> simp <;> ring
  rw [hd,add_assoc,← Finset.sum_add_distrib]
  refine congrArg (-D + ·) (Finset.sum_congr rfl fun d _ => ?_)
  simp only [← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Matrix.mul_smul,Matrix.mul_sub,mul_one,band,D]
  module

lemma trace_op (e : Even N.val) (U : F N) :
    trace (op f U) = ∑ _ : Component N, (3:ℂ) := by
  refine Finset.sum_congr rfl fun ⟨x,s,a⟩ _ => ?_
  change block (op f U) x a x a s s = _
  have hn (d : Fin 4) : x + unitStep d ≠ x := by
    haveI : Fact (1 < N.val) := ⟨size e⟩
    intro u
    simpa [unitStep] using congrFun (add_eq_left.mp u) d
  simp [blocks,link,edge,hn,band]

end
end TargetReconstruction.Step05.SignedLinks
