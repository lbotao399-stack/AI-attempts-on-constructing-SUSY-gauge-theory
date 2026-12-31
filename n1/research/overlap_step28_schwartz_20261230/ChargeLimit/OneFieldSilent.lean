import ChargeLimit.OneFieldBudget
import ChargeLimit.Invisible

/-! For a homogeneous solution the one-letter Gram matrices have zero diagonal. Positivity, continuity and separation turn this into vanishing of the finite graded actions. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Realization

lemma Single.sampled (h : Single W) {n : ℕ} {A : Test → Op T}
    (hc : OperatorPath A)
    (ha : ∀ f : Test, HasCompactSupport (⇑f) → ∃ p r, LocalAt T 0 r p (A f))
    (hz : ∀ f : ↥(B.atRadius n), A f (vacuum (kinBase W)) = 0)
    {f : Test} (hf : f ∈ Physical.supported n) : A f = 0 := by
  obtain ⟨p,r,hr⟩ := ha f (Physical.supported.compact hf)
  apply h.separating hr
  apply Subtype.ext
  rw [Submodule.coe_zero]
  have hu := isClosed_eq ((hc (vacuum (kinBase W))).continuous) (continuous_const (y:=(0:T.H)))
  refine closure_minimal ?_ hu (B.dense n hf)
  intro g hg
  exact congrArg T.domain.subtype (hz ⟨g,hg⟩)

lemma Single.equations (h : Single W)
    (he : ∀ i, Ward.error B (vacuumNumber (kinBase W)) z y w i [] = 0) :
    LocalEquations T z y w := by
  intro n f hf s
  refine h.sampled (B:=B) (path_insertion W z y w n s) (fun g hg => ?_) (fun g => ?_) hf
  · exact ⟨_,(Moment.operator_form n hg z y w 1 s).located T⟩
  exact (Ward.square_zero W n g s []).mp (he ⟨n,g,s⟩)

lemma actL_eval (V : Kinematics T) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) :
    domainEval V (actL z y i n d f) =
      δ (leftTest T z y i (innerIndex n)) (T.field d f) (sign (parity d)) (vacuum V) := by
  have hv : vec V [] = vacuum V := rfl
  simp only [actL,Ward.left,δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    map_sub,map_smul,prepend_eval,Ward.current_eval,domainEval_ket,leftTest,hv]

lemma actR_eval (V : Kinematics T) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) :
    domainEval V (actR z y i n d f) =
      δ (rightTest T z y i (innerIndex n)) (T.field d f) (sign (parity d)) (vacuum V) := by
  have hv : vec V [] = vacuum V := rfl
  simp only [actR,Ward.right,δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    map_sub,map_smul,prepend_eval,Ward.adjoint_eval,domainEval_ket,rightTest,hv]

lemma zero_actions (V : Kinematics T)
    (he : ∀ q : EnergyIndex B, comparison (vacuumNumber V) q z y w 0 = 0)
    (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : ↥(B.atRadius n)) :
    domainEval V (actR z y i n d f) = 0 ∧ domainEval V (actL z y i n d f) = 0 := by
  have hu := he ⟨n,f,d,i,i⟩
  simp only [comparison,zero_mul,sub_zero,← pairing] at hu
  obtain ⟨hr,hl⟩ := positive_pair _ _ hu
  exact ⟨Subtype.ext ((domainEval_val _ _).trans hr),Subtype.ext ((domainEval_val _ _).trans hl)⟩

theorem Single.silent (h : Single W)
    (he : ∀ q : EnergyIndex B, comparison (vacuumNumber (kinBase W)) q z y w 0 = 0)
    (i : Fin 2) : Silent (leftTest T z y i) ∧ Silent (rightTest T z y i) := by
  let V := kinBase W
  have ht (n : ℕ) : Adj (leftTest T z y i (innerIndex n)) (rightTest T z y i (innerIndex n)) :=
    current_adj V z y 3 (Fin.castAdd 2 i) (standard (innerIndex n))
  constructor
  · intro n d f hf
    have ha : OperatorPath (T.field d) := regular_field W d
    refine h.sampled (B:=B) (ha.action (ht n) (sign (parity d))) (fun g hg => ?_) (fun g => ?_) hf
    · exact ⟨_,((Moment.left z y i (innerIndex n)).action (Moment.Form.field d hg) (sign (parity d))).located T⟩
    change δ (leftTest T z y i (innerIndex n)) (T.field d g) (sign (parity d))
      (vacuum (kinBase W)) = 0
    rw [← actL_eval (z:=z) (y:=y) (kinBase W)]
    exact (zero_actions (kinBase W) he i n d g).2
  intro n d f hf
  have ha : OperatorPath (T.field d) := regular_field W d
  refine h.sampled (B:=B) (ha.action (ht n).symm (sign (parity d))) (fun g hg => ?_) (fun g => ?_) hf
  · exact ⟨_,((Moment.right z y i (innerIndex n)).action (Moment.Form.field d hg) (sign (parity d))).located T⟩
  change δ (rightTest T z y i (innerIndex n)) (T.field d g) (sign (parity d))
    (vacuum (kinBase W)) = 0
  rw [← actR_eval (z:=z) (y:=y) (kinBase W)]
  exact (zero_actions (kinBase W) he i n d g).1

end ChargeLimit.OneField
