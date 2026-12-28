import XuGap.BoostColumns

/-!
# The two Pauli rows of the lower momentum after the diagonal lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {g : Λ} {E : GapScale}

theorem SpinKinematics.dual_column (B : SpinKinematics Z.action) (g : Λ)
    (k : Momentum) (i j : Fin 2) {c d : ℂ}
    (h : B.matrix g (spinUnit i) = c • spinUnit i)
    (p : B.matrix g (spinUnit j) = d • spinUnit j) (r : conj d = d)
    (a : c ≠ 0) (b : d ≠ 0) :
    momentumPair (Z.action.onMomenta g k) (spinUnit i) (spinUnit j) =
      (c*d)⁻¹ * momentumPair k (spinUnit i) (spinUnit j) := by
  have e := B.dual g k (spinUnit i) (spinUnit j)
  have l : conj (d • spinUnit j) = d • spinUnit j := by
    have w : conj (d • spinUnit j) = conj d • conj (spinUnit j) := by ext m; simp
    rw [w,r,spinUnit_real]
  rw [h,dottedMap_unit,p,l,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,← mul_assoc,mul_comm d c] at e
  rw [← e,inv_mul_cancel_left₀ (mul_ne_zero a b)]

variable (h : B.matrix g (spinUnit 0) = (boostFactor E (1/2))⁻¹ • spinUnit 0)
    (p : B.matrix g (spinUnit 1) = boostFactor E (1/2) • spinUnit 1)

include h p in
theorem SpinKinematics.boost_momentum (k : Momentum) :
    Z.action.onMomenta g k = jointVector (forwardBoost E k) := by
  have a := boostFactor_ne E (1/2)
  have b := boostFactor_conj E (1/2)
  have d : conj ((boostFactor E (1/2))⁻¹) = (boostFactor E (1/2))⁻¹ := by rw [map_inv₀,b]
  have j : (↑(boostTime E k):ℂ) + boostSpace E k 2 =
      ((k 0:ℂ)+k 3) / ((E:ℝ):ℂ) := by
    exact_mod_cast (boost_light E k).1
  have l : (↑(boostTime E k):ℂ) - boostSpace E k 2 =
      ((E:ℝ):ℂ) * ((k 0:ℂ)-k 3) := by
    exact_mod_cast (boost_light E k).2
  apply momentumPair_columns
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_,?_⟩,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩
  · rw [B.dual_column g k _ _ h h d (inv_ne_zero a) (inv_ne_zero a),← pow_two,
      boostFactor_square_inv]
    simp [momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply]
    change _ = (↑(boostTime E k):ℂ) + boostSpace E k 2
    rw [j,div_eq_mul_inv,mul_comm]
  · rw [B.dual_column g k _ _ h p b (inv_ne_zero a) a,inv_mul_cancel₀ a,inv_one,one_mul]
    simp [momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply]
    rfl
  · rw [B.dual_column g k _ _ p h d a (inv_ne_zero a),mul_inv_cancel₀ a,inv_one,one_mul]
    simp [momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply]
    rfl
  rw [B.dual_column g k _ _ p p b a a,← pow_two,boostFactor_square,inv_inv]
  simp [momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply]
  exact l.symm

#print axioms XuGap.SpinKinematics.dual_column
#print axioms XuGap.SpinKinematics.boost_momentum

end XuGap
