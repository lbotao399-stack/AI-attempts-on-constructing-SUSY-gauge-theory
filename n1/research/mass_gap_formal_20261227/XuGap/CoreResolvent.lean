import XuGap.DenseInverse

/-!
# Resolvents and bounded observations

Only dense range on the common domain enters. Comparing parameters
by a contraction will allow each remote graph its own energy order.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {T : Module.End ℂ D} {s t : ℝ} {R S B : H →L[ℂ] H}

def shiftMap (T : Module.End ℂ D) (t : ℝ) : D →ₗ[ℂ] H :=
  D.subtype.comp (shifted T t)

theorem shiftMap_apply (T : Module.End ℂ D) (t : ℝ) (x : D) :
    shiftMap T t x = (x : H) + ((t : ℂ) * Complex.I) • (T x : H) := rfl

structure CoreResolvent (T : Module.End ℂ D) (t : ℝ) (R : H →L[ℂ] H) : Prop where
  dense : DenseRange (shiftMap T t)
  left : ∀ x, R (shiftMap T t x) = x
  contract : ∀ y, ‖R y‖ ≤ ‖y‖

theorem CoreResolvent.exists_of_dense [CompleteSpace H] (ht : T.IsSymmetric)
    (hd : DenseRange (shiftMap T t)) : ∃ R, CoreResolvent T t R := by
  obtain ⟨R,hl,hc⟩ := dense_inverse (shiftMap T t) D.subtype (shifted_lower ht t)
    (fun _ => le_rfl) hd
  exact ⟨R,hd,hl,hc⟩

theorem CoreResolvent.injective_of_pair (hd : Dense (D : Set H)) (ht : T.IsSymmetric)
    (h : CoreResolvent T t R) : Function.Injective R := by
  have pair : ∀ x : D, ∀ y : H, ⟪shiftMap T (-t) x,R y⟫_ℂ = ⟪(x : H),y⟫_ℂ := by
    intro x y
    refine h.dense.induction_on y (isClosed_eq
      (continuous_const.inner R.continuous) (continuous_const.inner continuous_id)) ?_
    intro z
    rw [h.left]
    simpa only [neg_neg] using shifted_pair ht (-t) x z
  intro x y e
  rw [← sub_eq_zero]
  apply hd.eq_zero_of_inner_left (𝕜 := ℂ)
  intro z
  apply inner_eq_zero_symm.mp
  rw [inner_sub_right,← pair z,← pair z,e,sub_self]

theorem CoreResolvent.parameter (h : CoreResolvent T t R) (k : CoreResolvent T s S)
    {a : ℝ} (ha : s = a*t) (y : H) :
    S ((a : ℂ) • y + ((1-a : ℝ) : ℂ) • R y) = R y := by
  refine h.dense.induction_on y (isClosed_eq (S.continuous.comp
    ((continuous_const.smul continuous_id).add (continuous_const.smul R.continuous)))
      R.continuous) ?_
  intro x
  rw [h.left,← k.left x]
  conv_lhs =>
    rw [k.left]
  congr 1
  rw [ha,shiftMap_apply,shiftMap_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    smul_add,smul_smul,sub_smul,one_smul,mul_assoc]
  abel

theorem CoreResolvent.intertwine (hd : Dense (D : Set H)) (ht : T.IsSymmetric)
    (h : CoreResolvent T t R) (h₀ : t ≠ 0) (b : Module.End ℂ D)
    (hb : ∀ x : D, B x = b x) (hc : ∀ v, B (R v) = R (B v)) (x : D) :
    T (b x) = b (T x) := by
  have e : shiftMap T t (b x) = B (shiftMap T t x) := by
    apply h.injective_of_pair hd ht
    rw [← hc,h.left,h.left,hb]
  rw [shiftMap_apply,shiftMap_apply,map_add,map_smul,hb,hb] at e
  have hz : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h₀) Complex.I_ne_zero
  exact Subtype.ext (smul_right_injective H hz (add_left_cancel e))

theorem CoreResolvent.adjoint [CompleteSpace H] (ht : T.IsSymmetric)
    (h : CoreResolvent T t R) (k : CoreResolvent T (-t) S) :
    ContinuousLinearMap.adjoint R = S := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right]
  refine h.dense.induction_on x (isClosed_eq (R.continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) ?_
  intro u
  refine k.dense.induction_on (p := fun v => ⟪R (shiftMap T t u),v⟫_ℂ =
    ⟪shiftMap T t u,S v⟫_ℂ) y (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner S.continuous)) ?_
  intro v
  rw [h.left,k.left]
  exact (shifted_pair ht t u v).symm

#print axioms XuGap.shiftMap_apply
#print axioms XuGap.CoreResolvent.exists_of_dense
#print axioms XuGap.CoreResolvent.injective_of_pair
#print axioms XuGap.CoreResolvent.parameter
#print axioms XuGap.CoreResolvent.intertwine
#print axioms XuGap.CoreResolvent.adjoint

end XuGap
