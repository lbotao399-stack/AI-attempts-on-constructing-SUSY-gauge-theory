import TargetReconstruction.Cone.Nodes
import TargetReconstruction.FluxInputs.AlgebraLabels

/- The matrix calculations are adapted from FluxInputs.AlgebraGamma and
FluxInputs.AlgebraCurrent. Only the action on labels enters here. -/
namespace TargetReconstruction.Cone.Turn
open Complex Paper Matrix Flux.Algebra
noncomputable section
set_option maxHeartbeats 400000

def wt (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

/-- A coordinate axis is represented by its weighted Pauli matrix. -/
theorem axis_quat (ν : Fin 4) : quaternion (axis ν) = wt ν • sigma ν := by
  fin_cases ν <;> simp [quaternion,axis,wt,sigma,Fin.sum_univ_three,PiLp.single_apply]

/-- Tracing against a Pauli matrix recovers a weighted coordinate. -/
theorem trace_quat (x : Space) (μ : Fin 4) :
    trace (sigma μ * quaternion x) / 2 = wt μ * x μ := by
  fin_cases μ <;> simp [quaternion,wt,sigma,pauli,Fin.sum_univ_three,trace_fin_two,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring_nf; simp

/-- The Wick weights convert the rotation matrix to the complex Lorentz matrix. -/
theorem wt_rot (A B : SL2) (R : Space → Space)
    (hr : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ) (μ ν : Fin 4) :
    (R (axis ν) μ : ℂ) * wt ν = wt μ * lor A B μ ν := by
  have e := trace_quat (R (axis ν)) μ
  rw [hr,axis_quat,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    smul_eq_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at e
  simp only [lor,of_apply]
  generalize trace (sigma μ * A.val * sigma ν * B.valᵀ) = t at *
  have sq (a : Fin 4) : wt a * wt a = metric a := by
    unfold wt metric
    split_ifs <;> simp
  have fourth : wt μ * wt μ * metric μ = 1 := by rw [sq,metric_sq]
  linear_combination -(wt μ * (metric μ : ℂ) * wt ν) * e +
    (wt μ * (metric μ : ℂ) * t / 2) * sq ν - ((R (axis ν) μ : ℂ) * wt ν) * fourth

/-- The adjugate changes the sign of the three spatial Pauli matrices. -/
theorem adj_sigma (μ : Fin 4) : adjugate (sigma μ) = (metric μ : ℂ) • sigma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [metric,sigma,pauli,adjugate_fin_two]

/-- In the inverse action the Pauli expansion uses rows of the Lorentz matrix. -/
theorem row_sigma (A B : SL2) (μ : Fin 4) :
    (A⁻¹).val * sigma μ * (B⁻¹).valᵀ = ∑ ν, lor A B μ ν • sigma ν := by
  refine (sigma_expand _).trans (Finset.sum_congr rfl fun ν _ => congrArg (· • sigma ν) ?_)
  have tr (M : Matrix (Fin 2) (Fin 2) ℂ) : trace M = trace (adjugate M) := by
    simp [adjugate_fin_two,trace_fin_two,add_comm]
  have inv (X : SL2) : adjugate (X⁻¹).val = X.val := by
    exact congrArg Subtype.val (inv_inv X)
  rw [tr,adjugate_mul_distrib,adjugate_mul_distrib,adjugate_mul_distrib,
    ← adjugate_transpose,inv,inv,adj_sigma,adj_sigma]
  simp only [lor,of_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [trace_mul_comm _ B.valᵀ]
  simp only [Matrix.mul_assoc]
  ring

/-- Adjugation is linear on two by two matrices. -/
theorem adj_sum (c : Fin 4 → ℂ) :
    adjugate (∑ ν, c ν • sigma ν) = ∑ ν, c ν • adjugate (sigma ν) := by
  simp only [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply,Fin.sum_univ_four]

def turned (A B : SL2) (μ : Fin 4) := ∑ ν, lor A B μ ν • diracGamma ν

/-- The gamma matrices intertwine the spin and vector transformations. -/
theorem gamma_spin (A B : SL2) (μ : Fin 4) :
    turned A B μ * spin A B = spin A B * diracGamma μ := by
  have t := row_sigma A B μ
  have u := congrArg adjugate t
  have inv (X : SL2) : adjugate (X⁻¹).val = X.val := by
    exact congrArg Subtype.val (inv_inv X)
  rw [adj_sum,adjugate_mul_distrib,adjugate_mul_distrib,← adjugate_transpose,
    inv,inv,← Matrix.mul_assoc] at u
  have q : turned A B μ = blocks 0 ((A⁻¹).val * sigma μ * (B⁻¹).valᵀ)
      (B.valᵀ * adjugate (sigma μ) * A.val) 0 := by
    unfold turned
    simp_rw [gamma_blocks]
    rw [t,u]
    simp only [Fin.sum_univ_four,blocks_smul,blocks_add,smul_zero,add_zero]
  have ha : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hb : (B⁻¹).valᵀ * B.valᵀ = 1 := by
    rw [← transpose_mul,← val_mul,mul_inv_cancel,val_one,transpose_one]
  rw [q,spin,gamma_blocks,blocks_mul,blocks_mul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_assoc,ha,hb,Matrix.mul_one]

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def tensor (g : Fin 4 → Mat) (z y : ℂ) (μ r s : Fin 4) :=
  z • (g r * g s * g μ) + y • (g μ * g r * g s)

/-- Multiplication by the spin matrix transfers each of the three gamma factors. -/
theorem tensor_spin (A B : SL2) (z y : ℂ) (μ r s : Fin 4) :
    tensor (turned A B) z y μ r s * spin A B =
    spin A B * tensor diracGamma z y μ r s := by
  have h (a b c : Fin 4) :
      turned A B a * turned A B b * turned A B c * spin A B =
        spin A B * (diracGamma a * diracGamma b * diracGamma c) := by
    rw [Matrix.mul_assoc,gamma_spin,← Matrix.mul_assoc,Matrix.mul_assoc _ (turned A B b),
      gamma_spin,← Matrix.mul_assoc,gamma_spin]
    simp only [Matrix.mul_assoc]
  simp only [tensor,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,h]

/-- Expanding the two contracted strength indices gives a double sum. -/
theorem pair_expand (A B : SL2) (r s : Fin 4) :
    turned A B r * turned A B s =
    ∑ ρ, ∑ σ, (lor A B r ρ * lor A B s σ) • (diracGamma ρ * diracGamma σ) := by
  unfold turned
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]

/-- The vector and strength contractions give the tensor of the transformed gammas. -/
theorem tensor_expand (A B : SL2) (z y : ℂ) (μ r s : Fin 4) :
    tensor (turned A B) z y μ r s =
    ∑ ν, ∑ ρ, ∑ σ, (lor A B μ ν * (lor A B r ρ * lor A B s σ)) •
      tensor diracGamma z y ν ρ σ := by
  unfold tensor
  rw [Matrix.mul_assoc (turned A B μ),pair_expand]
  unfold turned
  rw [Matrix.mul_sum,Matrix.sum_mul (s := Finset.univ) (f := fun ν => lor A B μ ν • diracGamma ν)]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  simp only [smul_smul,mul_comm,mul_assoc]

/-- At a strength label the coefficients of the current are the entries of its tensor. -/
theorem current_entry (z y : ℂ) (μ a r s b : Fin 4) :
    current z y μ a (.strength r s b) = tensor diracGamma z y μ r s a b := by
  simp [current,unit,Finset.sum_apply,Pi.single_apply,tensor,ite_and]

/-- The upper rows of the spin matrix act by the inverse of the first factor. -/
theorem upper (A B : SL2) (M : Mat) (α : Fin 2) (b : Fin 4) :
    (spin A B * M) (Fin.castAdd 2 α) b =
    ∑ β, (A⁻¹).val α β * M (Fin.castAdd 2 β) b := by
  rw [Matrix.mul_apply,← (finSumFinEquiv (m := 2) (n := 2)).sum_comp,Fintype.sum_sum_type]
  simp only [spin,blocks,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.symm_apply_apply]
  change (∑ β, (A⁻¹).val α β * M (Fin.castAdd 2 β) b) +
    (∑ β : Fin 2, (0 : ℂ) * M (Fin.natAdd 2 β) b) = _
  simp

/-- The target action on a strength component contracts all three indices. -/
theorem rotate_entry (A B : SL2) (z y : ℂ) (ν a r s b : Fin 4) :
    targetOps.rot (A,B) (current z y ν a) (.strength r s b) =
    ∑ ρ, ∑ σ, (lor A B r ρ * lor A B s σ) *
      (tensor diracGamma z y ν ρ σ * spin A B) a b := by
  change ∑ l, current z y ν a l * coeff A B l (.strength r s b) = _
  rw [field_sum]
  simp only [coeff,mul_zero,Finset.sum_const_zero,zero_add,current_entry,Matrix.mul_apply,
    Finset.mul_sum,mul_left_comm]

/-- The rotated current contracted with a Lorentz row turns only on its spin index. -/
theorem current_rot {o : Ops (Field → ℂ)} (h : ForTarget o) (A B : SL2) (z y : ℂ)
    (μ : Fin 4) (α : Fin 2) :
    ∑ ν, lor A B μ ν • o.rot (A,B) (current z y ν (Fin.castAdd 2 α)) =
    ∑ β, (A⁻¹).val α β • current z y μ (Fin.castAdd 2 β) := by
  rw [rot_target h]
  funext l
  cases l with
  | bilinear u =>
    have e (ν a : Fin 4) : targetOps.rot (A,B) (current z y ν a) (.bilinear u) = 0 := by
      change ∑ l, current z y ν a l * coeff A B l (.bilinear u) = 0
      rw [field_sum]
      simp [coeff,current,unit,Finset.sum_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,e,smul_zero,Finset.sum_const_zero]
    simp [current,unit,Finset.sum_apply]
  | strength r s b =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rotate_entry,current_entry]
    rw [← upper A B,← tensor_spin,tensor_expand]
    simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def J (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α : Fin 2) (μ : Fin 4) :=
  j (current z y μ (Fin.castAdd 2 α))

/-- The renormalized current obeys the same transformation law. -/
theorem current_map (h : TargetLabels o o' j) (A B : SL2) (z y : ℂ)
    (μ : Fin 4) (α : Fin 2) :
    ∑ ν, lor A B μ ν • o.rot (A,B) (J j z y α ν) =
    ∑ β, (A⁻¹).val α β • J j z y β μ := by
  simpa only [J,map_sum,map_smul,h.rot] using congrArg j (current_rot h.target A B z y μ α)

/-- Right multiplication by a unit quaternion, with the source axis of each row. -/
structure Frame where
  p : Equiv.Perm (Fin 4)
  s : Fin 4 → ℝ
  sign : ∀ i, s i = 1 ∨ s i = -1
  B : SL2
  unitary : B.val ∈ unitaryGroup (Fin 2) ℂ
  quat : ∀ x : Space, quaternion (WithLp.toLp 2 fun i => s i * x (p i)) = quaternion x * B.valᵀ

namespace Frame
variable (F : Frame)
def act (x : Space) : Space := WithLp.toLp 2 fun i => F.s i * x (F.p i)

theorem acts (x : Space) :
    quaternion (F.act x) = (1 : SL2).val * quaternion x * F.B.valᵀ := by
  rw [val_one, Matrix.one_mul]
  exact F.quat x

/-- With left factor one, the current keeps its spin index. -/
theorem normal (h : TargetLabels o o' j) (z y : ℂ) (α : Fin 2) (i : Fin 4) :
    wt i • J j z y α i =
      ((F.s i : ℂ) * wt (F.p i)) • o.rot (1,F.B) (J j z y α (F.p i)) := by
  have e := current_map h 1 F.B z y i α
  simp only [inv_one, val_one, Matrix.one_apply, ite_smul, zero_smul, one_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  rw [← e, Finset.smul_sum]
  simp only [smul_smul, ← wt_rot 1 F.B F.act F.acts]
  rw [Finset.sum_eq_single (F.p i)]
  · simp [act, axis, PiLp.single_apply]
  · intro ν _ hn
    simp [act, axis, PiLp.single_apply, Ne.symm hn]
  · simp

end Frame

end
end TargetReconstruction.Cone.Turn
