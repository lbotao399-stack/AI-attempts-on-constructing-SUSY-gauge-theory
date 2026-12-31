import ChargeLimit.Distant
import ChargeLimit.ShiftDerivative
import ChargeLimit.Continuity

/-! The commutator with the physical translation generator on one
compact insertion. The two differentiated vectors lie in Hilbert
space. There is no application of a field to an unknown derivative. -/
noncomputable section
open Paper Complex Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical

variable {T : QuantumTheory}

def insertionCLM (W : SectorBase T) (l : Paper.Field) (v : T.domain) :
    Test →L[ℂ] T.H where
  toLinearMap := T.domain.subtype.comp (insertion (kinBase W) [] l v)
  cont := (regular_field W l v).continuous

lemma shift_undo (V : Kinematics T) (x : X) (v : T.domain) :
    act V x 1 (act V (-x) 1 v) = v := by
  apply Subtype.ext
  have he := V.poincare_mul x (-x) 1 1
  rw [lorentz_one,one_mulVec,one_mul] at he
  change ((T.poincare (-x) 1).trans (T.poincare x 1)) v = (v:T.H)
  rw [← he]
  simp [V.poincare_one]

lemma shift_adjoint (V : Kinematics T) (l : Paper.Field) (f : Test)
    (u v : T.domain) (x : X) :
    ⟪T.poincare x 1 u,(T.field l (shiftBy x f) v:T.H)⟫_ℂ =
      ⟪T.poincare x 1 (dagger T l f u),(v:T.H)⟫_ℂ := by
  let b := act V (-x) 1 v
  have hb : act V x 1 b = v := shift_undo V x v
  have ht : ⟪T.poincare x 1 u,(T.field l (shiftBy x f) (act V x 1 b):T.H)⟫_ℂ =
      ⟪T.poincare x 1 (dagger T l f u),(act V x 1 b:T.H)⟫_ℂ := by
    rw [← shift_field,act_val,act_val,
      LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,field_adj V l f]
  rwa [hb] at ht

theorem drift_component (W : SectorBase T) (l : Paper.Field)
    {f : Test} (hf : HasCompactSupport (⇑f)) (u v : T.domain) (μ : Fin 4) :
    ⟪T.momentum μ u,(T.field l f v:T.H)⟫_ℂ -
      ⟪T.momentum μ (dagger T l f u),(v:T.H)⟫_ℂ =
        I * ⟪(u:T.H),(T.field l (partialTest f μ) v:T.H)⟫_ℂ := by
  have hd (b : T.domain) : HasDerivAt (orbit T μ b) (deriv (orbit T μ b) 0) 0 :=
    (W.momentum_domain μ _ b.property).hasDerivAt
  have ha := (hd u).inner ℂ (shift_derivative (insertionCLM W l v) hf μ)
  have hb := (hd (dagger T l f u)).inner ℂ (hasDerivAt_const (0:ℝ) (v:T.H))
  have he : (fun t => ⟪orbit T μ u t,insertionCLM W l v (forward f μ t)⟫_ℂ) =
      fun t => ⟪orbit T μ (dagger T l f u) t,(v:T.H)⟫_ℂ :=
    funext fun _ => shift_adjoint (kinBase W) l f u v _
  rw [he,forward_zero,orbit_at_zero (kinBase W)] at ha
  have h := ha.unique hb
  rw [inner_zero_right,zero_add,inner_neg_right] at h
  change ⟪-I • deriv (orbit T μ u) 0, insertionCLM W l v f⟫_ℂ -
    ⟪-I • deriv (orbit T μ (dagger T l f u)) 0,(v:T.H)⟫_ℂ =
    I * ⟪(u:T.H),insertionCLM W l v (partialTest f μ)⟫_ℂ
  rw [inner_smul_left,inner_smul_left,map_neg,Complex.conj_I,neg_neg,← h]
  ring

def driftField (T : QuantumTheory) (k : Fin 4 → ℂ) (l : Paper.Field) (f : Test) : Op T :=
  ∑ μ, (k μ * I) • T.field l (partialTest f μ)

theorem field_drift (W : SectorBase T) (k : Fin 4 → ℂ) (l : Paper.Field)
    {f : Test} (hf : HasCompactSupport (⇑f)) (u v : T.domain) :
    drift k (T.field l f) (dagger T l f) u v = ⟪(u:T.H),(driftField T k l f v:T.H)⟫_ℂ := by
  simp only [drift,momentumForm,driftField,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [← mul_sub,drift_component W l hf,mul_assoc]

end ChargeLimit.Physical
