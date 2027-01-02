import Paper.FlatMode

/-! # A zero mode of a flat field is parallel

At zero curvature the Wilson difference estimate has no volume error.
Every signed covariant difference of a massless zero mode vanishes. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

theorem parallel (V : GaugeField N) (f : ∀ x i j, plaquette V x i j = 1)
    (v : Component N → ℂ) (h : overlap cut V *ᵥ v = 0) :
    ∀ i, hopping cut V i *ᵥ v = v := by
  have r : Regular V := by intro x i j _; simp [f,adjoint_one]
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom V cut (plaq_regular V r)
  have w : YM.CF.Lat.PlaqBound adjointHom V 0 := by
    intro x i j _
    have p : ‖adjoint (plaquette V x i j) - 1‖ ≤ 0 := by simp [f,adjoint_one]
    convert p using 3
    change adjoint _=adjoint _
    congr 1
    simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
    rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
      show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
    simp only [plaquette,_root_.mul_inv_rev,mul_assoc]
    rfl
  have d := difference_bound (YM.CF.Lat.frame adjointHom V cut) s
    (le_refl 0) (by norm_num)
    (fun i j hij => YM.CF.Lat.shiftNear adjointHom V cut i j hij.ne le_rfl w) v
  have z : Paper.sq (0 : Component N → ℂ) = 0 := by simp [Paper.sq]
  rw [overlap_is cut V r,h,z] at d
  simp only [Real.sqrt_zero,zero_mul,mul_zero,add_zero] at d
  intro i
  have g := (Finset.single_le_sum (f:=fun j =>
    Paper.sq ((1-(YM.CF.Lat.frame adjointHom V cut).T j) *ᵥ v))
    (fun j _ => sq_nonneg' _) (Finset.mem_univ i)).trans d
  change Paper.sq ((1-YM.CF.Lat.shift adjointHom V cut i) *ᵥ v) ≤ 0 at g
  rw [shift_is,sub_mulVec,one_mulVec] at g
  funext p
  have a := (Finset.single_le_sum (f:=fun q => ‖(v-hopping cut V i *ᵥ v) q‖^2)
    (fun q _ => sq_nonneg _) (Finset.mem_univ p)).trans g
  symm
  simpa [sub_eq_zero] using a

end
end Paper.FlatMode
