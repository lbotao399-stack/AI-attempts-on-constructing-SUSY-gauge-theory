import ActualMidpointRawBlock

/-! Literal reflected diagonal spin blocks. The global physical
negative half has exactly minus the reflected positive H block after
the physical R change of basis, not just matching quadratic traces. -/
namespace Paper.ActualMidpointDiagonalBlock
open Matrix Complex Step18Aux.Boundary Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointRawBlock
noncomputable section
variable {N : ℕ+}

abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ

def spinBlock (H : FieldOp N) (x y : Lattice N) (a b : Fin 3) : SpinMat :=
  fun s t => H (x,s,a) (y,t,b)

def onsiteBlock (x y : Lattice N) (a b : Fin 3) : SpinMat :=
  if x=y ∧ a=b then (3:ℂ) • gammaFive else 0

def forwardBlock (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (a b : Fin 3) : SpinMat :=
  if x+unitStep i=y then
    (edgeSign cut i x * adjoint (U (x,i)) a b) • (gammaFive * minusProj i) else 0

def backwardBlock (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (a b : Fin 3) : SpinMat :=
  if y+unitStep i=x then
    (edgeSign cut i y * adjoint (U (y,i)) b a) • (gammaFive * plusProj i) else 0

theorem spin_block_formula (cut : Lattice N) (U : GaugeField N)
    (x y : Lattice N) (a b : Fin 3) :
    spinBlock (hermitianWilson cut U) x y a b =
      onsiteBlock x y a b - ∑ i, (forwardBlock cut U i x y a b + backwardBlock cut U i x y a b) := by
  ext s t
  unfold spinBlock
  rw [H_expanded]
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,H_forward_entry,H_backward_entry]
  congr 1
  · by_cases hx : x=y <;> by_cases hab : a=b <;> simp [onsiteBlock,onSpin,hx,hab,Matrix.one_apply]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : x+unitStep i=y <;> by_cases h2 : y+unitStep i=x <;>
      simp [forwardBlock,backwardBlock,h1,h2] <;> ring

def spinConj (A : SpinMat) : SpinMat := temporalRᴴ * A * temporalR

theorem spinConj_add (A B : SpinMat) : spinConj (A+B) = spinConj A + spinConj B := by
  simp [spinConj,mul_add,add_mul]
theorem spinConj_sub (A B : SpinMat) : spinConj (A-B) = spinConj A - spinConj B := by
  simp [spinConj,mul_sub,sub_mul]
theorem spinConj_sum {J : Type} (s : Finset J) (f : J → SpinMat) :
    spinConj (∑ j ∈ s, f j) = ∑ j ∈ s, spinConj (f j) := by
  simp [spinConj,Finset.mul_sum,Finset.sum_mul]
theorem spinConj_smul (z : ℂ) (A : SpinMat) :
    spinConj (z • A) = z • spinConj A := by
  simp [spinConj,mul_smul_comm,smul_mul_assoc]
theorem spinConj_zero : spinConj 0 = 0 := by simp [spinConj]

theorem mirror_eq_iff (axis : Fin 4) (x y : Lattice N) :
    midReflect axis x = midReflect axis y ↔ x=y := by
  constructor
  · intro h
    have q := congrArg (midReflect axis) h
    rwa [midReflect_twice,midReflect_twice] at q
  · intro h; rw [h]

theorem reflected_onsite (axis : Fin 4) (x y : Lattice N) (a b : Fin 3) :
    spinConj (onsiteBlock (midReflect axis x) (midReflect axis y) a b) =
      -onsiteBlock x y a b := by
  simp only [onsiteBlock,mirror_eq_iff]
  by_cases h : x=y ∧ a=b
  · rw [if_pos h,if_pos h,spinConj_smul]
    unfold spinConj
    rw [packed_onsite,smul_neg]
  · simp [h,spinConj_zero]

theorem mirror_spatial_forward_iff (axis i : Fin 4) (x y : Lattice N) (hi : i≠axis) :
    midReflect axis x+unitStep i=midReflect axis y ↔ x+unitStep i=y := by
  rw [← midReflect_shift_tan axis i x hi,mirror_eq_iff]

theorem mirror_normal_forward_iff (axis : Fin 4) (x y : Lattice N) :
    midReflect axis x+unitStep axis=midReflect axis y ↔ y+unitStep axis=x := by
  have hs := midReflect_shift_norm axis y
  constructor
  · intro h
    have h' : midReflect axis x = midReflect axis y-unitStep axis := eq_sub_iff_add_eq.mpr h
    rw [← hs] at h'
    exact ((mirror_eq_iff axis x (y+unitStep axis)).mp h').symm
  · intro h
    have h' := congrArg (midReflect axis) h
    rw [hs] at h'
    rw [← h']
    abel

/-- Spatial reflected forward block. Color row order and projector
orientation remain spatial, but R changes the chirality sign. -/
theorem reflected_spatial_forward (P : ℕ) (hN : N.val≠1)
    (U : GaugeField (N*2)) (i : Fin 4) (hi : i≠3)
    (x y : Lattice N) (a b : Fin 3) :
    spinConj (forwardBlock (retimedCut P 3) (fermionLinks U) i
      (midReflect 3 x) (midReflect 3 y) a b) =
    -forwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) i x y a b := by
  unfold forwardBlock
  rw [mirror_spatial_forward_iff 3 i x y hi]
  by_cases h : x+unitStep i=y
  · rw [if_pos h,if_pos h,spinConj_smul,retimed_tangent_sign P 3 i x hi,
      fermion_reflect_tangent hN 3 i x U hi]
    unfold spinConj
    rw [packed_spatial_minus i hi,smul_neg]
  · simp [h,spinConj_zero]

theorem reflected_spatial_backward (P : ℕ) (hN : N.val≠1)
    (U : GaugeField (N*2)) (i : Fin 4) (hi : i≠3)
    (x y : Lattice N) (a b : Fin 3) :
    spinConj (backwardBlock (retimedCut P 3) (fermionLinks U) i
      (midReflect 3 x) (midReflect 3 y) a b) =
    -backwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) i x y a b := by
  unfold backwardBlock
  rw [mirror_spatial_forward_iff 3 i y x hi]
  by_cases h : y+unitStep i=x
  · rw [if_pos h,if_pos h,spinConj_smul,retimed_tangent_sign P 3 i y hi,
      fermion_reflect_tangent hN 3 i y U hi]
    unfold spinConj
    rw [packed_spatial_plus i hi,smul_neg]
  · simp [h,spinConj_zero]

/-- Temporal reflected forward block becomes backward on the reflected
gauge field; inverse adjoint color and the retimed sign are literal. -/
theorem reflected_temporal_forward (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (U : GaugeField (N*2)) (x y : Lattice N) (a b : Fin 3) :
    spinConj (forwardBlock (retimedCut P 3) (fermionLinks U) 3
      (midReflect 3 x) (midReflect 3 y) a b) =
    -backwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) 3 x y a b := by
  unfold forwardBlock backwardBlock
  rw [mirror_normal_forward_iff 3 x y]
  by_cases h : y+unitStep 3=x
  · rw [if_pos h,if_pos h,spinConj_smul]
    have hs := retimed_normal_sign (N:=N) P hN 3 y
    rw [h] at hs
    rw [hs,fermion_reflect_normal (by omega) 3 y U]
    have hr := midReflect_shift_norm 3 y
    rw [h] at hr
    rw [← hr,adjoint_inv_eq_star]
    simp only [Matrix.star_apply,adjoint_real]
    unfold spinConj
    rw [packed_temporal_minus,smul_neg]
  · simp [h,spinConj_zero]

theorem reflected_temporal_backward (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (U : GaugeField (N*2)) (x y : Lattice N) (a b : Fin 3) :
    spinConj (backwardBlock (retimedCut P 3) (fermionLinks U) 3
      (midReflect 3 x) (midReflect 3 y) a b) =
    -forwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) 3 x y a b := by
  unfold forwardBlock backwardBlock
  rw [mirror_normal_forward_iff 3 y x]
  by_cases h : x+unitStep 3=y
  · rw [if_pos h,if_pos h,spinConj_smul]
    have hs := retimed_normal_sign (N:=N) P hN 3 x
    rw [h] at hs
    rw [hs,fermion_reflect_normal (by omega) 3 x U]
    have hr := midReflect_shift_norm 3 x
    rw [h] at hr
    rw [← hr,adjoint_inv_eq_star]
    simp only [Matrix.star_apply,adjoint_real]
    unfold spinConj
    rw [packed_temporal_plus,smul_neg]
  · simp [h,spinConj_zero]

/-- Complete literal diagonal block reflection. Restricting both sites
to a half yields exactly the −H_y in the varying-midpoint matrix. -/
theorem physical_reflected_diagonal (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (U : GaugeField (N*2)) (x y : Lattice N) (a b : Fin 3) :
    spinConj (spinBlock (hermitianWilson (retimedCut P 3) (fermionLinks U))
      (midReflect 3 x) (midReflect 3 y) a b) =
    -spinBlock (hermitianWilson (retimedCut P 3) (fermionLinks (reflectGauge 3 U))) x y a b := by
  rw [spin_block_formula,spin_block_formula,spinConj_sub,reflected_onsite,spinConj_sum]
  have hs : ∀ i : Fin 4,
      spinConj (forwardBlock (retimedCut P 3) (fermionLinks U) i
          (midReflect 3 x) (midReflect 3 y) a b +
        backwardBlock (retimedCut P 3) (fermionLinks U) i
          (midReflect 3 x) (midReflect 3 y) a b) =
      -(forwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) i x y a b +
        backwardBlock (retimedCut P 3) (fermionLinks (reflectGauge 3 U)) i x y a b) := by
    intro i
    rw [spinConj_add]
    by_cases hi : i=3
    · subst i
      rw [reflected_temporal_forward P hP hN U x y a b,
        reflected_temporal_backward P hP hN U x y a b]
      abel
    · rw [reflected_spatial_forward P (by omega) U i hi x y a b,
        reflected_spatial_backward P (by omega) U i hi x y a b]
      abel
  simp_rw [hs]
  rw [Finset.sum_neg_distrib]
  abel

end
end Paper.ActualMidpointDiagonalBlock
#print axioms Paper.ActualMidpointDiagonalBlock.physical_reflected_diagonal
