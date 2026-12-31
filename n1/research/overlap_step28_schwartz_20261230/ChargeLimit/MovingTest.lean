import ChargeLimit.SpinContinuity
import ChargeLimit.AffineFamily
import ChargeLimit.Continuity

/-! Continuity of a moving field tested against a fixed bra.
No spectrum, differentiability or strong continuity of the group
representation is used. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Frames CoreDomain

theorem push_continuous (f : Test) : Continuous fun p : X × Spin => push p.1 p.2 f := by
  refine affine_continuous Prod.fst (fun p : X × Spin => (L p.2⁻¹).toContinuousLinearMap)
    (fun p => (L p.2).toContinuousLinearMap) continuous_fst
    (L_continuous.comp (continuous_inv.comp continuous_snd)) (L_continuous.comp continuous_snd)
    (fun p => inverse' p.2) f _ ?_
  intro p x
  obtain ⟨y,rfl⟩ := event_onto p.1 p.2 x
  refine (push_eval p.1 p.2 f y).trans ?_
  change f y = f (L p.2⁻¹ (p.1 + L p.2 y - p.1))
  rw [add_sub_cancel_left,inverse]

variable {T : QuantumTheory} (V : Kinematics T) (t : Tempered T)

def fieldCLM (V : Kinematics T) (t : Tempered T) (l : Paper.Field) (u : T.domain) :
    Test →L[ℂ] T.H where
  toLinearMap := T.domain.subtype.comp (insertion V [] l u)
  cont := continuous_subtype_val.comp (strong_test (insertion V [] l u)
    (continuous_insertion V t [] l u))

include V t

lemma moving_dagger (l : Paper.Field) (f : Test) (u : T.domain) :
    Continuous fun p : X × Spin => (dagger T l (push p.1 p.2 f) u:T.H) := by
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul]
  exact continuous_finsetSum _ fun m _ =>
    ((fieldCLM V t m u).continuous.comp (continuous_mirror.comp (push_continuous f))).const_smul _

def OrbitContinuous (T : QuantumTheory) (u : T.H) : Prop :=
  Continuous fun p : X × Spin => T.poincare p.1 p.2 u

theorem moving_inner (l : Paper.Field) (f : Test) (u v : T.domain)
    (hv : OrbitContinuous T v) :
    Continuous fun p : X × Spin => ⟪(u:T.H),T.poincare p.1 p.2 (T.field l f v)⟫_ℂ := by
  have he (p : X × Spin) :
      ⟪(u:T.H),T.poincare p.1 p.2 (T.field l f v)⟫_ℂ =
        ∑ m, covariance p.2 l m *
          ⟪(dagger T m (push p.1 p.2 f) u:T.H),T.poincare p.1 p.2 v⟫_ℂ := by
    rw [V.covariant p.1 p.2 l f _ v (act V p.1 p.2 v) (push_eval p.1 p.2 f) rfl,inner_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [inner_smul_right,← field_adj V m (push p.1 p.2 f) u (act V p.1 p.2 v),act_val]
  simp_rw [he]
  exact continuous_finsetSum _ fun m _ => ((covariance_continuous l m).comp continuous_snd).mul
    ((moving_dagger V t m f u).inner hv)

end ChargeLimit.Physical
