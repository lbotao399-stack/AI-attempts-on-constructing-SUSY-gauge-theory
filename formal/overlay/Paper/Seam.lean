import Paper.GramOverlap
import YM.CF.Mir.Border

/-! # The change of the antiperiodic seams

The flow uses the last link on every circle. The target uses the
link opposite the origin. Keep the substitution on the insertion. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}
open YM.CF.Mir
variable (c d : Lattice N)


theorem seam_sign :
    let S := diagonal (fun i : Component N => edging c d i.1)
    Sᵀ = S ∧ star S = S ∧ S * S = 1 := by
  intro S
  refine ⟨diagonal_transpose _,?_,?_⟩
  · rw [Matrix.star_eq_conjTranspose,diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => edging_r c d i.1)
  unfold S
  rw [diagonal_mul_diagonal]
  simp [edging_n]

theorem seam_spin (A : Op (Fin 4)) :
    Carry (diagonal (fun i : Component N => edging c d i.1)) (onSpin A) (onSpin A) := by
  unfold Carry
  ext ⟨x,i,a⟩ ⟨y,k,b⟩
  rw [diagonal_mul,mul_diagonal]
  by_cases e : x = y
  · subst e; exact mul_comm _ _
  simp [onSpin,e]

theorem seam_hop (U : GaugeField N) (i : Fin 4) :
    let S := diagonal (fun a : Component N => edging c d a.1)
    Carry S (hopping d U i) (hopping c U i) ∧
    Carry S (star (hopping d U i)) (star (hopping c U i)) := by
  intro S
  have t : hopping d U i * S = S * hopping c U i := by
    unfold S
    ext ⟨x,j,a⟩ ⟨y,k,b⟩
    rw [mul_diagonal,diagonal_mul]
    by_cases e : x + unitStep i = y
    · subst e
      simp only [hopping,Matrix.of_apply,ite_true]
      have h : edging c d x * (if x i = c i then -1 else 1) =
        (if x i = d i then -1 else 1) * edging c d (x + unitStep i) := edge_jump c d x i
      rw [mul_right_comm,← h,mul_assoc]
    simp [hopping,e]
  refine ⟨t,?_⟩
  have k := congrArg star t.symm
  rw [star_mul,star_mul,show star S = S from (seam_sign c d).2.1] at k
  have w := congrArg (fun A => S * A * S) k.symm
  have z : S * S = 1 := (seam_sign c d).2.2
  rwa [← mul_assoc,z,one_mul,mul_assoc S _ S,mul_assoc (star _) S S,z,mul_one] at w

/-- Moving the antiperiodic seams preserves the overlap spectrum. -/
theorem seam_overlap (U : GaugeField N) (h : Regular U) :
    Carry (diagonal (fun i : Component N => edging c d i.1)) (overlap d U) (overlap c U) := by
  let S := diagonal (fun i : Component N => edging c d i.1)
  have e : Carry S (Lat.frame adjointHom U d).H (Lat.frame adjointHom U c).H := by
    rw [hermitian_is,hermitian_is]
    unfold hermitianWilson wilson
    apply (seam_spin c d gammaFive).mul
    refine Carry.one.neg.add (Carry.sum _ fun i => ?_)
    obtain ⟨a,b⟩ := seam_hop c d U i
    exact (Carry.one.sub ((a.add b).smul _)).add
      ((seam_spin c d _).mul ((a.sub b).smul _))
  have k := e.projector (band _ _ _ (plaq_regular _ h)) (band _ _ _ (plaq_regular _ h))
  rw [← overlap_is d U h,← overlap_is c U h,overlap_split,overlap_split]
  have g := seam_spin c d gammaFive
  exact ((Carry.one.sub g).smul _).add (g.mul k)

theorem seam_det :
    (diagonal (fun i : Component N => edging c d i.1)).det = 1 := by
  let S := diagonal (fun i : Component N => edging c d i.1)
  have a : onSpin chargeConj * S = S * onSpin chargeConj := seam_spin c d _
  have e := pfaffian_congr (pairs N) (onSpin chargeConj) S
  rw [show Sᵀ = S from (seam_sign c d).1,← a,mul_assoc,
    show S * S = 1 from (seam_sign c d).2.2,mul_one] at e
  exact mul_right_cancel₀ charge_ne (e.symm.trans (one_mul _).symm)

/-- The same diagonal substitution must act on every gluino in the insertion. -/
theorem seam_word (U : GaugeField N) (h : Regular U) (m : ℝ) (A : Grassmann N) :
    let S := diagonal (fun i : Component N => edging c d i.1)
    berezin (gaussian (onSpin chargeConj * massive c U m) * subst S A) =
    berezin (gaussian (onSpin chargeConj * massive d U m) * A) := by
  intro S
  have j : Carry S (massive d U m) (massive c U m) :=
    (Carry.one.smul _).add ((seam_overlap c d U h).smul _)
  have k : onSpin chargeConj * massive d U m * S = S * (onSpin chargeConj * massive c U m) :=
    (seam_spin c d chargeConj).mul j
  have e := berezin_subst S (gaussianOn (onSpin chargeConj * massive d U m) * A)
  rw [map_mul,gaussian_subst,show Sᵀ = S from (seam_sign c d).1,mul_assoc,k,← mul_assoc,
    show S * S = 1 from (seam_sign c d).2.2,one_mul,seam_det,one_mul] at e
  exact e

theorem seam_mass (U : GaugeField N) (h : Regular U) (m : ℝ) :
    gluinoIntegral c U m 0 = gluinoIntegral d U m 0 := by
  have t := seam_word c d U h m 1
  dsimp only at t
  rw [map_one,mul_one,mul_one,gluino_berezin _ _ h,gluino_berezin _ _ h] at t
  exact mul_right_cancel₀ mass_ne t
end
end Paper.Occupied
