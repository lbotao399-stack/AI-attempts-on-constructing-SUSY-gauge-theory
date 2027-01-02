import Paper.Wilson
import Paper.Grassmann

/-! # Exact one-link translation on the antiperiodic torus

The sign on every outgoing hop from the cut is the same sign that must
act on an odd field when the cut is crossed.  The conjugation uses the
full real functional calculus, including the zero eigenspace.
-/
namespace Paper.Reflection
open Matrix MeasureTheory YM.CF
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

def shiftLinks (v : Lattice N) (U : GaugeField N) : GaugeField N :=
  fun e => U (e.1 + v, e.2)

theorem shiftLinks_integral (v : Lattice N) (f : GaugeField N → ℂ) :
    (∫ U, f (shiftLinks v U) ∂gaugeMeasure N) = ∫ U, f U ∂gaugeMeasure N := by
  let R := ((Equiv.addRight v).prodCongr (Equiv.refl (Fin 4))).symm
  have he : shiftLinks v =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Lattice N × Fin 4 => SU2) R) := by
    funext U e
    obtain ⟨j,rfl⟩ := R.surjective e
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact congrArg U (R.symm_apply_apply j)
  rw [he]
  exact (measurePreserving_piCongrLeft (α := fun _ : Lattice N × Fin 4 => SU2)
    (fun _ => haar) R).integral_comp' f

theorem shiftLinks_plaquette (v : Lattice N) (U : GaugeField N) (x : Lattice N) (i j : Fin 4) :
    plaquette (shiftLinks v U) x i j = plaquette U (x+v) i j := by
  simp only [plaquette,shiftLinks,add_right_comm x (unitStep i) v,add_right_comm x (unitStep j) v]

theorem shiftLinks_weight (v : Lattice N) (U : GaugeField N) (β : ℝ) (w : SU2 → ℝ) :
    wilsonWeight β w (shiftLinks v U) = wilsonWeight β w U := by
  unfold wilsonWeight
  refine Fintype.prod_equiv ((Equiv.addRight v).prodCongr (Equiv.refl _)) _ _ ?_
  rintro ⟨x,i,j⟩
  simp only [shiftLinks_plaquette,Equiv.prodCongr_apply,Equiv.coe_refl,Prod.map,id_eq,Equiv.coe_addRight]

def doubleStep (i : Fin 4) : Lattice N := unitStep i + unitStep i

theorem shiftLinks_coarse (U : GaugeField (N*2)) (i : Fin 4) :
    fermionLinks (shiftLinks (doubleStep i) U) = shiftLinks (unitStep i) (fermionLinks U) := by
  funext e
  simp only [fermionLinks,shiftLinks,site_twice]
  rw [add_right_comm (fineSite e.1) (unitStep e.2) (doubleStep i)]
  simp only [doubleStep,add_assoc]

variable (cut : Lattice N) (i : Fin 4)

def hopSign (x : Lattice N) : ℂ := if x i = cut i then -1 else 1

theorem hopSign_sq (x : Lattice N) : hopSign cut i x * hopSign cut i x = 1 := by
  unfold hopSign
  split <;> simp

theorem hopSign_real (x : Lattice N) : star (hopSign cut i x) = hopSign cut i x := by
  unfold hopSign
  split <;> simp

theorem hopSign_square (x : Lattice N) (j : Fin 4) :
    hopSign cut i x * hopSign cut i (x + unitStep j) * hopSign cut j (x + unitStep i) =
      hopSign cut j x := by
  by_cases e : i = j
  · subst j
    rw [mul_assoc,hopSign_sq,mul_one]
  have a : hopSign cut i (x + unitStep j) = hopSign cut i x := by
    simp [hopSign,unitStep,Pi.single_eq_of_ne e]
  have b : hopSign cut j (x + unitStep i) = hopSign cut j x := by
    simp [hopSign,unitStep,Pi.single_eq_of_ne (Ne.symm e)]
  rw [a,b,hopSign_sq,one_mul]

def shiftComponent (N : ℕ+) (i : Fin 4) : Equiv.Perm (Component N) :=
  (Equiv.addRight (unitStep i)).prodCongr (Equiv.refl _)

def shiftMatrix : FieldOp N := Matrix.of fun p q =>
  if shiftComponent N i p = q then hopSign cut i p.1 else 0

theorem shiftMatrix_star : star (shiftMatrix cut i) = (shiftMatrix cut i)ᵀ := by
  ext p q
  simp only [Matrix.star_apply,shiftMatrix,Matrix.of_apply,transpose_apply,apply_ite star,
    hopSign_real,star_zero]

theorem shiftMatrix_apply (A : FieldOp N) (p q : Component N) :
    (shiftMatrix cut i * A * (shiftMatrix cut i)ᵀ) p q =
      hopSign cut i p.1 * hopSign cut i q.1 *
        A (shiftComponent N i p) (shiftComponent N i q) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,shiftMatrix,Matrix.of_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

def shiftUnit : UNI (Component N) := by
  have h : shiftMatrix cut i * star (shiftMatrix cut i) = 1 := by
    rw [shiftMatrix_star]
    have e := shiftMatrix_apply cut i 1
    rw [mul_one] at e
    ext p q
    simp only [e,Matrix.one_apply,Equiv.apply_eq_iff_eq]
    split
    · subst q
      rw [hopSign_sq,mul_one]
    · rw [mul_zero]
  exact ⟨_,mul_eq_one_comm.mp h,h⟩

theorem shiftUnit_apply (A : FieldOp N) (p q : Component N) :
    twist (shiftUnit cut i) A p q =
      hopSign cut i p.1 * hopSign cut i q.1 * A (p.1+unitStep i,p.2) (q.1+unitStep i,q.2) := by
  rw [twist_formula,show (shiftUnit cut i).val = shiftMatrix cut i from rfl,
    shiftMatrix_star,shiftMatrix_apply]
  rfl

theorem shiftUnit_spin (A : Matrix (Fin 4) (Fin 4) ℂ) :
    twist (shiftUnit cut i) (onSpin A) = onSpin A := by
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [shiftUnit_apply]
  simp only [onSpin,Matrix.of_apply,add_left_inj]
  split
  · subst y
    rw [hopSign_sq,one_mul]
  · rw [mul_zero]

theorem shiftUnit_hopping (U : GaugeField N) (j : Fin 4) :
    twist (shiftUnit cut i) (hopping cut U j) = hopping cut (shiftLinks (unitStep i) U) j := by
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [shiftUnit_apply]
  simp only [hopping,Matrix.of_apply,add_right_comm x (unitStep i) (unitStep j),add_left_inj,
    shiftLinks]
  split
  · subst y
    rw [← mul_assoc]
    exact congrArg (· * _) (hopSign_square cut i x j)
  · rw [mul_zero]

theorem shiftUnit_hermitian (U : GaugeField N) :
    twist (shiftUnit cut i) (hermitianWilson cut U) =
      hermitianWilson cut (shiftLinks (unitStep i) U) := by
  simp only [hermitianWilson,wilson,map_mul,map_neg,map_one,map_add,map_sum,map_sub,map_smul,
    map_star,shiftUnit_hopping,shiftUnit_spin]

theorem shiftUnit_overlap (U : GaugeField N) :
    twist (shiftUnit cut i) (overlap cut U) = overlap cut (shiftLinks (unitStep i) U) := by
  have hs : IsSelfAdjoint (hermitianWilson cut U) := by
    rw [← hermitian_is]
    exact (Lat.frame adjointHom U cut).selfadjoint
  have hc : Continuous (twist (shiftUnit cut i)) := by
    change Continuous (fun X => twist (shiftUnit cut i) X)
    simp only [twist_formula]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hf : ContinuousOn Real.sign (spectrum ℝ (hermitianWilson cut U)) :=
    (hermitianWilson cut U).finite_real_spectrum.continuousOn _
  unfold overlap
  rw [map_smul,map_add,map_one,map_mul,shiftUnit_spin,
    StarAlgHomClass.map_cfc (S:=ℝ) _ _ _ hf hc hs (hs.map _),shiftUnit_hermitian]

theorem shiftMatrix_det : (shiftMatrix cut i).det = 1 := by
  have e := pfaffian_congr (pairs N) (onSpin chargeConj) (shiftMatrix cut i)ᵀ
  have v := shiftUnit_spin cut i chargeConj
  rw [twist_formula,show (shiftUnit cut i).val = shiftMatrix cut i from rfl,shiftMatrix_star] at v
  rw [transpose_transpose,v,det_transpose] at e
  exact mul_right_cancel₀ charge_ne (e.symm.trans (one_mul _).symm)

theorem shiftMatrix_kernel (U : GaugeField (N*2)) :
    (shiftMatrix cut i)ᵀ *
      (onSpin chargeConj * overlap cut (fermionLinks (shiftLinks (doubleStep i) U))) *
      shiftMatrix cut i = onSpin chargeConj * overlap cut (fermionLinks U) := by
  have a : star (shiftMatrix cut i) * shiftMatrix cut i = 1 := (shiftUnit cut i).property.1
  rw [shiftLinks_coarse,← shiftUnit_overlap,← shiftUnit_spin cut i chargeConj,← map_mul,
    twist_formula,show (shiftUnit cut i).val = shiftMatrix cut i from rfl,← shiftMatrix_star,
    ← mul_assoc,← mul_assoc,a,one_mul,mul_assoc,a,mul_one,shiftUnit_spin]

theorem shiftMatrix_gluino (x : Lattice N) (u : Fin 4) (b : Fin 3) :
    subst (shiftMatrix cut i) (gluino (x,u,b)) =
      hopSign cut i x • gluino (x+unitStep i,u,b) := by
  change subst _ (gen _) = _
  rw [subst_gen]
  simp only [shiftMatrix,Matrix.of_apply,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem shiftMatrix_field (U : GaugeField (N*2)) (x : Lattice N)
    (hx : x i ≠ cut i) (m : Field) :
    subst (shiftMatrix cut i) (latticeField x (shiftLinks (doubleStep i) U) m) =
      latticeField (x+unitStep i) U m := by
  have hs : hopSign cut i x = 1 := if_neg hx
  cases m with
  | bilinear u =>
    simp only [latticeField,map_sub,map_sum,map_smul,map_mul,shiftMatrix_gluino,hs,one_smul,
      map_one,map_nsmul]
  | strength a b c =>
    simp only [latticeField,map_sum,map_smul,shiftMatrix_gluino,hs,one_smul,fieldStrength,
      shiftLinks_plaquette,site_twice,doubleStep,add_assoc]

set_option maxHeartbeats 600000 in
theorem latticeIntegral_shift (β : ℝ) (w : SU2 → ℝ)
    (F : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β w F = latticeIntegral β w
      (fun U => subst (shiftMatrix (opposite N) i) (F (shiftLinks (doubleStep i) U))) := by
  unfold latticeIntegral
  rw [← shiftLinks_integral (doubleStep i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [shiftLinks_weight]
  refine congrArg (fun z : ℂ => (wilsonWeight β w U : ℂ) * z) ?_
  let R := shiftMatrix (opposite N) i
  let M := onSpin chargeConj * overlap (opposite N) (fermionLinks (shiftLinks (doubleStep i) U))
  have h := berezin_subst R (gaussianOn M * F (shiftLinks (doubleStep i) U))
  unfold R M at h
  rw [map_mul,gaussian_subst,shiftMatrix_kernel,shiftMatrix_det,one_mul] at h
  exact h.symm

/-- Translation covariance of the mixed columns in the target functional.
No regularity or nonvanishing assumptions on the gauge density are needed. -/
theorem expectation_shift (β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (x : Fin k → Lattice N)
    (hx : ∀ j, x j i ≠ opposite N i) :
    (expectation β w fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod) =
    (expectation β w fun U =>
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j + unitStep i) U m).prod) := by
  unfold expectation
  rw [latticeIntegral_shift i β w]
  congr 2
  funext U
  simp only [map_list_prod,List.map_ofFn,Function.comp_def,map_sum,map_smul,
    shiftMatrix_field (opposite N) i U _ (hx _)]

end
end Paper.Reflection
