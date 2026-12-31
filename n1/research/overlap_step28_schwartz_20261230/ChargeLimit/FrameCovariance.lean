import ChargeLimit.TrivialSpin
import ChargeLimit.TransformedLocal
import ChargeLimit.VacuumBlock

/-! The constructed projections commute with the full Poincaré action. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} {W : SectorBase T} {A B : Op T}

lemma adj_transform (V : Kinematics T) (a : X) (S : Spin) {C : Op T}
    (ha : Adj A C) (ht : ∀ u, act V a S (A u) = B (act V a S u)) :
    Adj B (act V a S * C * undo V a S) := by
  have he : B = act V a S * A * undo V a S := by
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply,Module.End.mul_apply,ht,act_undo]
  rw [he,mul_assoc _ C]
  exact (((undo_adj V a S).symm.mul ha).mul (undo_adj V a S))

variable [FiniteDimensional ℂ (Fixed W)]

lemma action_transform (ha : LocalPoly A) (hb : LocalPoly B) (a : X) (S : Spin)
    (ht : ∀ u, act (kinBase W) a S (A u) = B (act (kinBase W) a S u)) (x : Fixed W) :
    action W B x = T.poincare a S (action W A x) := by
  let V := kinBase W
  obtain ⟨C,_,hc⟩ := ha.adjoint V
  apply (image W hb (adj_transform V a S hc ht) x).unique W
  intro p
  have h (u : T.domain) :
      ⟪T.poincare a S (action W A x),(act V a S u:T.H)⟫_ℂ =
      ⟪(x:T.H),((act V a S*C*undo V a S) (act V a S u):T.H)⟫_ℂ := by
    rw [Module.End.mul_apply,undo_act,Module.End.mul_apply,act_val,act_val,
      LinearIsometryEquiv.inner_map_map,← invariant W a S x,LinearIsometryEquiv.inner_map_map]
    exact image W ha hc x u
  simpa only [act_undo] using h (undo V a S p)

namespace Frame
variable (F : Frame W) (i : Size W) (a : X) (S : Spin)

lemma commute_word {w : Word} (hw : CompactWord w) :
    F.Q i (T.poincare a S (vec (kinBase W) w)) = T.poincare a S (F.Q i (vec (kinBase W) w)) := by
  let V := kinBase W
  obtain ⟨B,hb,he⟩ := local_transformed V a S hw
  have ht : T.poincare a S (vec V w) = (B (Physical.vacuum V):T.H) := by
    change (act V a S (product T w (Physical.vacuum V)):T.H) = _
    rw [he,fixed]
  have ha := (local_product T hw).1
  rw [ht,F.apply_vacuum i hb,action_transform ha hb a S he,vec,F.apply_vacuum i ha,map_smul]

theorem commute (x : T.H) :
    F.Q i (T.poincare a S x) = T.poincare a S (F.Q i x) := by
  have hc := isClosed_eq ((F.Q i).continuous.comp (T.poincare a S).continuous)
    ((T.poincare a S).continuous.comp (F.Q i).continuous)
  refine closure_minimal ?_ hc (W.cyclic x)
  intro v hv
  change F.Q i (T.poincare a S v) = T.poincare a S (F.Q i v)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    rw [← product_word]
    exact hc.mem_of_tendsto (vec_cuts W w)
      (Eventually.of_forall fun n => F.commute_word i a S (truncated_compact n w))
  | zero => simp only [map_zero]
  | add _ _ _ _ ih ik => rw [map_add,map_add,map_add,map_add,ih,ik]
  | smul z _ _ ih => rw [map_smul,map_smul,map_smul,map_smul,ih]

end Frame
end ChargeLimit.Vacua
