import XuGap.ActualDoublePowerCore
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (D : Submodule ℂ H)

theorem actualDoubleOff_commutator (N A B : Module.End ℂ D) :
    gradedAction (actualDoubleDiag D N) false (actualDoubleOff D A B) =
      actualDoubleOff D (gradedAction N false A) (gradedAction N false B) := by
  ext x
  rw [← actualDoublePair_eta D x]
  simp only [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,
    actualDoubleOff_pair,actualDoubleDiag_pair,Submodule.coe_sub]
  rfl

theorem actualDoubleOff_regular (N A B : Module.End ℂ D)
    (hA : EnergyRegular N A) (hB : EnergyRegular N B) :
    EnergyRegular (actualDoubleDiag D N) (actualDoubleOff D A B) := by
  have hiter (r : ℕ) : ((gradedAction (actualDoubleDiag D N) false)^r) (actualDoubleOff D A B) =
      actualDoubleOff D (((gradedAction N false)^r) A) (((gradedAction N false)^r) B) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,ih,actualDoubleOff_commutator,
        Module.End.mul_apply,Module.End.mul_apply]
  intro r
  obtain ⟨C,hC,ha⟩ := hA r
  obtain ⟨E,hE,hb⟩ := hB r
  refine ⟨C+E,by positivity,fun x => ?_⟩
  rw [hiter]
  let u := actualDoubleFst D x
  let v := actualDoubleSnd D x
  have hu : ‖N u‖ ≤ ‖actualDoubleDiag D N x‖ :=
    WithLp.norm_fst_le H (actualDoubleDiag D N x:GraphSpace H)
  have hv : ‖N v‖ ≤ ‖actualDoubleDiag D N x‖ :=
    WithLp.norm_snd_le H (actualDoubleDiag D N x:GraphSpace H)
  change ‖graphPair ((((gradedAction N false)^r) A) v:H) ((((gradedAction N false)^r) B) u:H)‖ ≤ _
  rw [add_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [graphPair_norm]
  have h1 := (ha v).trans (mul_le_mul_of_nonneg_left hv hC)
  have h2 := (hb u).trans (mul_le_mul_of_nonneg_left hu hE)
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hC hE) (sq_nonneg ‖actualDoubleDiag D N x‖)]

theorem actualDoubleOff_skew (F G : Module.End ℂ D)
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ) :
    CoreSkew (actualDoubleOff D (-G) F) := by
  have hr (x y : D) : ⟪(G x:H),(y:H)⟫_ℂ = ⟪(x:H),(F y:H)⟫_ℂ := by
    have hh := congrArg (starRingEnd ℂ) (h y x)
    rw [inner_conj_symm,inner_conj_symm] at hh
    exact hh.symm
  intro x y
  change ⟪(actualDoubleOff D (-G) F x:GraphSpace H),(y:GraphSpace H)⟫_ℂ =
    -⟪(x:GraphSpace H),(actualDoubleOff D (-G) F y:GraphSpace H)⟫_ℂ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪((-G) (actualDoubleSnd D x):H),(actualDoubleFst D y:H)⟫_ℂ+
    ⟪(F (actualDoubleFst D x):H),(actualDoubleSnd D y:H)⟫_ℂ =
    -(⟪(actualDoubleFst D x:H),((-G) (actualDoubleSnd D y):H)⟫_ℂ+
    ⟪(actualDoubleSnd D x:H),(F (actualDoubleFst D y):H)⟫_ℂ)
  rw [LinearMap.neg_apply,LinearMap.neg_apply,Submodule.coe_neg,Submodule.coe_neg,
    inner_neg_left,inner_neg_right,h,hr]
  ring

#print axioms XuGap.actualDoubleOff_commutator
#print axioms XuGap.actualDoubleOff_regular
#print axioms XuGap.actualDoubleOff_skew
end XuGap
