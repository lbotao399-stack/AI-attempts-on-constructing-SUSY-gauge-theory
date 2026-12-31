import ChargeLimit.LocalPoly

/-! Translate a compact polynomial far in one fixed space direction,
allowing any fixed spacetime offset. The radius used to absorb the
offset does not depend on the large parameter. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} {p q : Bool} {r s : ℝ} {A B : Op T}

def displace (V : Kinematics T) (x : X) (A : Op T) : Op T :=
  act V x 1 * A * undo V x 1

lemma displace_act (V : Kinematics T) (x : X) (A : Op T) (u : T.domain) :
    displace V x A (act V x 1 u) = act V x 1 (A u) := by
  rw [displace,Module.End.mul_apply,undo_act,Module.End.mul_apply]

lemma displace_vac (V : Kinematics T) (x : X) (A : Op T) :
    displace V x A (vacuum V) = act V x 1 (A (vacuum V)) := by
  simpa only [fixed] using displace_act V x A (vacuum V)

lemma displace_adj (V : Kinematics T) (x : X) (ha : Adj A B) :
    Adj (displace V x A) (displace V x B) := by
  unfold displace
  rw [mul_assoc _ B]
  exact (((undo_adj V x 1).symm.mul ha).mul (undo_adj V x 1))

lemma within_offset {f : Test} (hf : Within 0 r f) (a : Spatial) (b : X) :
    Within a (r+‖b‖) (shiftBy (point a+b) f) := by
  intro x hx
  have he : x - (point a + b) ∈ tsupport f :=
    (continuous_id.sub (continuous_const (y:=point a+b))).closure_preimage_subset
      (Function.support f) hx
  have hh := hf _ he
  rw [point_zero,sub_zero,← sub_sub] at hh
  simpa only [sub_add_cancel] using
    (norm_add_le (x-point a-b) b).trans (add_le_add_left hh _)

lemma local_displace (V : Kinematics T) (a : Spatial) (b : X)
    (h : LocalAt T 0 r p A) : LocalAt T a (r+‖b‖) p (displace V (point a+b) A) := by
  let k := point a+b
  have he (C D : Op T) (ht : ∀ u, act V k 1 (C u) = D (act V k 1 u)) :
      displace V k C = D := by
    ext u
    change (act V k 1 (C (undo V k 1 u)):T.H) = _
    rw [ht,act_undo]
  induction h with
  | one => rw [he 1 1 (fun _ => rfl)]; exact .one
  | zero => rw [he 0 0 (fun _ => map_zero _)]; exact .zero _
  | field l hf =>
    rw [he _ _ (shift_field V k l _)]
    exact .field l (within_offset hf a b)
  | @smul _ C z _ ih =>
    rw [he _ (z • displace V k C) (fun u => by rw [LinearMap.smul_apply,map_smul,← displace_act]; rfl)]
    exact .smul z ih
  | @add _ C D _ _ ih ik =>
    rw [he _ (displace V k C + displace V k D) (fun u => by rw [LinearMap.add_apply,map_add,← displace_act,← displace_act]; rfl)]
    exact .add ih ik
  | @mul _ _ C D _ _ ih ik =>
    rw [he _ (displace V k C * displace V k D) (fun u => by rw [Module.End.mul_apply,← displace_act,← displace_act]; rfl)]
    exact .mul ih ik

end ChargeLimit.Vacua
