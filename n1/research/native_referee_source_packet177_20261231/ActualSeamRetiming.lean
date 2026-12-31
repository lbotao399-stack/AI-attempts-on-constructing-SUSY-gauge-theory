import Paper.Bilinear

/-!
Literal AP cut movement at the actual gluino sites. The fine gauge
field, Haar measure and two-link products do not change.
-/
namespace Paper.ActualSeamRetiming
open Matrix Complex
noncomputable section

def seamSign {ι : Type*} [DecidableEq ι] (c x : ι) : ℂ :=
  if x = c then -1 else 1

theorem sign_sq {ι : Type*} [DecidableEq ι] (c x : ι) :
    seamSign c x * seamSign c x = 1 := by
  by_cases h : x = c <;> simp [seamSign,h]

theorem sign_real {ι : Type*} [DecidableEq ι] (c x : ι) :
    star (seamSign c x) = seamSign c x := by
  by_cases h : x = c <;> simp [seamSign,h]

/-- The literal forward edge sign changes from c to c−1. -/
theorem forward_sign {ι : Type*} [AddGroup ι] [One ι] [DecidableEq ι] (c x : ι) :
    seamSign c x * seamSign c x * seamSign c (x + 1) =
      seamSign (c - 1) x := by
  rw [sign_sq,one_mul]
  unfold seamSign
  rw [show x + 1 = c ↔ x = c - 1 from eq_sub_iff_add_eq.symm]

variable {N : ℕ+}

def movedCut (cut : Lattice N) (axis : Fin 4) : Lattice N :=
  Function.update cut axis (cut axis - 1)

def rowSign (cut : Lattice N) (axis : Fin 4) (x : Lattice N) : ℂ :=
  seamSign (cut axis) (x axis)

def retimer (cut : Lattice N) (axis : Fin 4) : FieldOp N :=
  diagonal fun p => rowSign cut axis p.1

theorem row_sq (cut : Lattice N) (axis : Fin 4) (x : Lattice N) :
    rowSign cut axis x * rowSign cut axis x = 1 := sign_sq _ _

theorem retimer_sq (cut : Lattice N) (axis : Fin 4) :
    retimer cut axis * retimer cut axis = 1 := by
  rw [retimer,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext p
  exact row_sq cut axis p.1

theorem retimer_transpose (cut : Lattice N) (axis : Fin 4) :
    (retimer cut axis)ᵀ = retimer cut axis := by
  simp [retimer]

theorem retimer_star (cut : Lattice N) (axis : Fin 4) :
    star (retimer cut axis) = retimer cut axis := by
  ext p q
  by_cases h : p = q
  · subst q
    simp [retimer,rowSign,sign_real]
  · simp [retimer,diagonal_apply,h,Ne.symm h]

theorem spin_commutes (cut : Lattice N) (axis : Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    retimer cut axis * onSpin M = onSpin M * retimer cut axis := by
  ext p q
  simp only [retimer,diagonal_mul,mul_diagonal,onSpin,Matrix.of_apply]
  by_cases h : p.1=q.1
  · simp [h,mul_comm]
  · simp [h]

theorem edge_sign (cut : Lattice N) (axis i : Fin 4) (x : Lattice N) :
    rowSign cut axis x * seamSign (cut i) (x i) *
      rowSign cut axis (x + unitStep i) =
      seamSign (movedCut cut axis i) (x i) := by
  by_cases h : i=axis
  · subst i
    simp only [rowSign,movedCut,Function.update_self,Pi.add_apply,unitStep,Pi.single_eq_same]
    exact forward_sign _ _
  · have e : (x+unitStep i) axis=x axis := by
      simp [unitStep,Pi.single_eq_of_ne (Ne.symm h)]
    have e' : rowSign cut axis (x+unitStep i) = rowSign cut axis x := by
      unfold rowSign
      rw [e]
    rw [e',mul_right_comm,row_sq,one_mul]
    simp [movedCut,Function.update_of_ne h]

/-- Actual author hopping matrix is changed by this diagonal site sign,
including arbitrary spin/color row and every spatial direction. -/
theorem hopping_move (cut : Lattice N) (axis i : Fin 4) (U : GaugeField N) :
    retimer cut axis * hopping cut U i * retimer cut axis =
      hopping (movedCut cut axis) U i := by
  ext p q
  simp only [retimer,mul_diagonal,diagonal_mul,hopping,Matrix.of_apply]
  by_cases h : p.1 + unitStep i = q.1
  · rw [if_pos h,if_pos h,← h]
    change rowSign cut axis p.1 *
      (seamSign (cut i) (p.1 i) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (U (p.1,i)) p.2.2 q.2.2)) *
      rowSign cut axis (p.1+unitStep i) =
      seamSign (movedCut cut axis i) (p.1 i) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (U (p.1,i)) p.2.2 q.2.2)
    rw [← edge_sign cut axis i p.1]
    ring
  · simp [h]

/-- The Jacobian is exactly one: twelve spin-color slots at each
actual site, and a real sign in each. -/
theorem retimer_det (cut : Lattice N) (axis : Fin 4) :
    det (retimer cut axis) = 1 := by
  unfold retimer
  rw [det_diagonal,Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  rw [Fintype.prod_prod_type]
  unfold rowSign seamSign
  by_cases h : x axis = cut axis <;>
    simp [h,Fin.prod_univ_four,Fin.prod_univ_three] <;> norm_num

theorem gluino_move (cut : Lattice N) (axis : Fin 4) (p : Component N) :
    subst (retimer cut axis) (gluino p) =
      rowSign cut axis p.1 • gluino p := by
  change subst (diagonal fun q => rowSign cut axis q.1) (gen p) = _
  rw [subst_diagonal]
  rfl

/-- The full arbitrary source polynomial transforms by the same exact
substitution, no field-selective seam convention. -/
theorem gaussian_move (cut : Lattice N) (axis : Fin 4) (M : FieldOp N)
    (Y : Grass (Component N)) :
    berezinOn (gaussianOn ((retimer cut axis) * M * (retimer cut axis)) *
      subst (retimer cut axis) Y) = berezinOn (gaussianOn M * Y) := by
  have h := berezin_subst (retimer cut axis) (gaussianOn M * Y)
  rw [map_mul,gaussian_subst,retimer_transpose,retimer_det,one_mul] at h
  exact h

end
end Paper.ActualSeamRetiming
#print axioms Paper.ActualSeamRetiming.hopping_move
#print axioms Paper.ActualSeamRetiming.gaussian_move
