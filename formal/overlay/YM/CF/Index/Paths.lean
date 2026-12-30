import YM.CF.Index.Mod4
import YM.CF.Scroll.Harpy

/-! # Kernels built from path transports

The improved projector of the blocking construction comes from a kernel whose part of
displacement `z` carries the holonomy of a lattice path. Such kernels make sense in every
representation. Along a slow section the clutching matrix intertwines them up to the length
of the paths times the slowness. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open Tulip (leap leap_end leap_dim)
open Rush (wind)
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

section Walks
variable {s : Side} {x : Bkg s} {v : Site s → Vect} {d : ℝ}
lemma turn_back (g : E) (y : Vect) : turn g⁻¹ (turn g y)=y := by
  rw [← turn_seq,inv_mul_cancel]; unfold turn; rw [double_one,act_one]
lemma step_slow (h : Slow x v d) (a : Step) (y : Site s) : ‖turn (a.read x y) (v (y+a.vec))-v y‖ ≤ d := by
  obtain ⟨i,b⟩ := a; cases b
  · exact (h y i).le
  · have e := (h (y-step i) i).le
    rw [sub_add_cancel] at e
    change ‖turn (x (y-step i,i))⁻¹ (v (y+-step i))-v y‖ ≤ d
    rw [← sub_eq_add_neg]
    have q := turn_norm (x (y-step i,i))⁻¹ (turn (x (y-step i,i)) (v y)-v (y-step i))
    rw [turn_sub,turn_back,norm_sub_rev] at q
    rw [q]; exact e
/-- Transport along a walk moves a slow section by at most the length times the slowness. -/
lemma walk_slow (h : Slow x v d) (w : Walk) (y : Site s) : ‖turn (travel x y w) (v (stop y w))-v y‖ ≤ w.length*d := by
  induction w generalizing y with
  | nil => simp only [travel,stop]; unfold turn; rw [double_one,act_one,sub_self,norm_zero]; simp
  | cons a w ih =>
    simp only [travel,stop,List.length_cons]
    rw [turn_seq]
    have e := step_slow h a y
    have f := ih (y+a.vec)
    rw [← turn_norm (a.read x y),turn_sub] at f
    have t := norm_sub_le_norm_sub_add_norm_sub (turn (a.read x y) (turn (travel x (y+a.vec) w) (v (stop (y+a.vec) w)))) (turn (a.read x y) (v (y+a.vec))) (v y)
    push_cast; linarith
end Walks

section Linear
lemma clutch_sub (x y : Vect) : clutch (x-y)=clutch x-clutch y := by
  ext (⟨a,b⟩|⟨a,b⟩) (⟨c,e⟩|⟨c,e⟩) <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [clutch,quat,cc] <;> ring
lemma clutch_smul (r : ℝ) (x : Vect) : clutch (r • x)=r • clutch x := by
  ext (⟨a,b⟩|⟨a,b⟩) (⟨c,e⟩|⟨c,e⟩) <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [clutch,quat,cc]
lemma clutch_norm (x : Vect) : ‖clutch x‖ ≤ ‖x‖ := by
  by_cases h : x=0
  · subst h; have e := clutch_smul 0 0; rw [zero_smul,zero_smul] at e; rw [e]; simp
  have hp : 0<‖x‖ := norm_pos_iff.mpr h
  have hu : ‖(‖x‖⁻¹ • x)‖=1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne']
  have e : clutch x=‖x‖ • clutch (‖x‖⁻¹ • x) := by rw [← clutch_smul,smul_inv_smul₀ hp.ne']
  rw [e,norm_smul,norm_norm,CStarRing.norm_of_mem_unitary (clutch_mem hu),mul_one]
end Linear

section Kernels
variable {n : Type} [Fintype n] [DecidableEq n]
lemma spin_left [Nonempty n] (A : Op SpinIdx) : ‖A ⊗ₖ (1 : Op n)‖ ≤ ‖A‖ := by
  let f : Op SpinIdx →⋆ₐ[ℂ] Op (SpinIdx×n) :=
    { toFun := fun A => A ⊗ₖ (1 : Op n)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by rw [op_kron_mul,mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun A B => Matrix.add_kronecker ..
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one,Algebra.algebraMap_eq_smul_one]
      map_star' := fun A => by rw [op_star_kron,star_one] }
  exact NonUnitalStarAlgHom.norm_apply_le f A
lemma spin_kron [Nonempty n] (A : Op SpinIdx) (B : Op n) : ‖A ⊗ₖ B‖ ≤ ‖A‖*‖B‖ := by
  rw [show A ⊗ₖ B=(A ⊗ₖ (1 : Op n))*((1 : Op SpinIdx) ⊗ₖ B) by rw [op_kron_mul,mul_one,one_mul]]
  exact (norm_mul_le _ _).trans (mul_le_mul (spin_left A) (replicas_bound B) (norm_nonneg _) (norm_nonneg _))
lemma wind_norm {N : Side} (x : Site N) (z : Cover) : ‖wind x z‖=1 := by simp [wind,Rush.fee_norm]

variable {N : Side} (R : E →* UNI n) (x : Bkg (More N)) (f : Cover → Op SpinIdx)
/-- The holonomy from `node i` along the chosen path of displacement `z`. -/
abbrev along (o : Lattice.Order) (z : Cover) (i : Site N) : E := travel x (node i) (leap z o)
/-- The part of displacement `z`. -/
def layer (o : Lattice.Order) (z : Cover) : Op (Tx N n) :=
  jump (Equiv.addRight (wrap N z)) fun i => wind i z • (f z ⊗ₖ (R (along x o z i)).val)
lemma layer_norm [Nonempty n] (o z) : ‖layer R x f o z‖ ≤ ‖f z‖ := by
  refine jump_bound _ _ (norm_nonneg _) fun i => ?_
  rw [norm_smul,wind_norm,one_mul]
  exact (spin_kron _ _).trans (by rw [CStarRing.norm_of_mem_unitary (R _).property,mul_one])
lemma layer_sum [Nonempty n] (h : Summable fun z => ‖f z‖) (o) : Summable (layer R x f o) :=
  h.of_norm_bounded (layer_norm R x f o)
/-- The kernel, averaged over the orders of the axes. -/
def kern : Op (Tx N n) := (Fintype.card Lattice.Order:ℝ)⁻¹ • ∑ o, ∑' z, layer R x f o z
/-- The Hermitian kernel `K + K* - 1`. -/
def improved : Op (Tx N n) := kern R x f+star (kern R x f)-1

/-- For the adjoint this is the kernel used by the blocking construction. -/
lemma kern_matter (h : ∀ i j, Summable fun z => ‖f z i j‖) (hf : Summable fun z => ‖f z‖) :
    Tulip.love N (kern matter x f)=Tulip.dialW N f (Tulip.profile x) := by
  have e (o) : Tulip.love N (∑' z, layer matter x f o z)=Tulip.tourP N f o (Tulip.profile x) := by
    have r := Scroll.report x f o h
    have t : ∀ z, Tulip.love N (layer matter x f o z)=_ := fun z => rfl
    rw [r.2]
    let L : Op (Model N) →L[ℂ] Op (Tulip.Single N) := (Tulip.love N).toAlgEquiv.toLinearMap.toContinuousLinearMap
    exact L.map_tsum (layer_sum matter x f hf o)
  unfold kern Tulip.dialW
  rw [show ((Fintype.card Lattice.Order:ℝ)⁻¹ • ∑ o, ∑' z, layer matter x f o z : Op (Tx N Slot))=((Fintype.card Lattice.Order:ℝ)⁻¹:ℂ) • ∑ o, ∑' z, layer matter x f o z by
    ext a b; simp [Matrix.smul_apply]]
  rw [map_smul,map_sum]; simp only [e]
  ext a b; simp [Matrix.smul_apply]
end Kernels
end YM.CF.Index.Section
