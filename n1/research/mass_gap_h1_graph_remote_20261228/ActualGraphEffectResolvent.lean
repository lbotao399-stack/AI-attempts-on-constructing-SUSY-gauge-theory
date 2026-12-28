import XuGap.ActualFieldGraphEffect
import XuGap.ActualDoublePowerCore
import XuGap.GraphInverse
noncomputable section
namespace XuGap
open Filter Topology
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H) (F G : Module.End ℂ D)
variable (hd : Dense (D:Set H))
variable (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)

theorem actualGraph_resolvent_projection (t : ℝ)
    (R : GraphSpace H →L[ℂ] GraphSpace H)
    (r : CoreInverse (actualDoubleOff D (-G) F) t R)
    (w : GraphSpace H) :
    ((actualFieldGraph D F G hd h).proj t w).snd =
      w.snd-(t:ℂ) • (R w).snd := by
  let S := actualFieldGraph D F G hd h
  have ht := r.pos
  have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine r.dense.induction_on (p := fun w => (S.proj t w).snd =
      w.snd-(t:ℂ) • (R w).snd) w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  let u := actualDoubleFst D x
  let v := actualDoubleSnd D x
  let a := graphPair ((t:ℂ) • (u:H)) (F u:H)
  let b := graphPair (-(G v:H)) ((t:ℂ) • (v:H))
  have ha : a ∈ S.scaledGraph t := by
    change graphPair ((t:ℂ) • (u:H)) ((t:ℂ) • (F u:H)) ∈ S.space
    exact S.space.smul_mem (t:ℂ) (actualFieldGraph_rel D F G hd h u)
  have hb (z : GraphSpace H) (hz : z ∈ S.scaledGraph t) : ⟪b,z⟫_ℂ = 0 := by
    have hh := actualFieldGraph_dual D F G hd h v _ _ hz
    change ⟪(t:ℂ) • z.snd,(v:H)⟫_ℂ = ⟪z.fst,(G v:H)⟫_ℂ at hh
    have hrev := congrArg (starRingEnd ℂ) hh
    rw [inner_conj_symm,inner_conj_symm,inner_smul_right] at hrev
    rw [WithLp.prod_inner_apply]
    change ⟪-(G v:H),z.fst⟫_ℂ+⟪(t:ℂ) • (v:H),z.snd⟫_ℂ = 0
    rw [inner_neg_left,inner_smul_left,Complex.conj_ofReal,hrev,neg_add_cancel]
  have hb0 : S.proj t b = 0 := by
    have he := S.proj_energy t b
    rw [hb _ (S.proj_mem t b),Complex.zero_re] at he
    exact norm_eq_zero.mp (by nlinarith)
  have hab : (corePencil (actualDoubleOff D (-G) F) t x:GraphSpace H) = a+b := by
    unfold corePencil
    rw [← actualDoublePair_eta D x]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,actualDoubleOff_pair,
      Submodule.coe_add,Submodule.coe_smul,LinearMap.neg_apply]
    apply (WithLp.equiv 2 (H×H)).injective
    apply Prod.ext
    · rfl
    · change (t:ℂ) • (v:H)+(F u:H) = (F u:H)+(t:ℂ) • (v:H)
      exact add_comm _ _
  rw [hab,map_add,S.proj_fix t a ha,hb0,add_zero]
  have hr : R (a+b)= (x:GraphSpace H) := by rw [← hab,r.inverse]
  rw [hr]
  change (F u:H) = (F u:H)+(t:ℂ) • (v:H)-(t:ℂ) • (v:H)
  exact (add_sub_cancel_right _ _).symm

theorem actualGraph_effect_resolvent (t : ℝ)
    (R : GraphSpace H →L[ℂ] GraphSpace H)
    (r : CoreInverse (actualDoubleOff D (-G) F) t R) (y : H) :
    (actualFieldGraph D F G hd h).effect t y =
      y-(t:ℂ) • (R (graphPair 0 y)).snd := by
  rw [FieldGraph.effect_apply,actualGraph_resolvent_projection D F G hd h t R r]
  rfl

#print axioms XuGap.actualGraph_resolvent_projection
#print axioms XuGap.actualGraph_effect_resolvent
end XuGap
