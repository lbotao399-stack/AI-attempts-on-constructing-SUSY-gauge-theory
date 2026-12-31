import ChargeLimit.OneFieldEnergy
import ChargeLimit.WardEvaluation
import ChargeLimit.WeakAction
import ChargeLimit.TargetLimits

/-! The vacuum images of the two finite graded actions. Both have grade two even with the Majorana conjugation and arbitrary smearing. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Realization FromTarget
variable {n : ℕ} {d : Paper.Field} {f : Test}

def actL (z y : ℂ) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) : Formal :=
  δ (Ward.left z y i (innerIndex n)) (prepend d f) (sign (parity d)) (ket [])

def actR (z y : ℂ) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) : Formal :=
  δ (Ward.right z y i (innerIndex n)) (prepend d f) (sign (parity d)) (ket [])

lemma left_image (W : SectorBase T) (a : Supersymmetry T) (i : Fin 2)
    (hf : f ∈ Physical.supported n) :
    evaluation (kinBase W) (actL a.z a.y i n d f) =
      a.Q i (T.field d f (vacuum (kinBase W))) := by
  let V := kinBase W
  have hv : vec (kinBase W) [] = vacuum V := rfl
  rw [weak_action W (direct_limit a i) (a.vacuum i (vacuum V) rfl).1
    (field_adj V d f) (field_at V _ d hf),left_eq,← domainEval_val]
  simp only [actL,Ward.left,δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    map_sub,map_smul,prepend_eval,Ward.current_eval,domainEval_ket,leftTest,hv]

lemma right_image (W : SectorBase T) (a : Supersymmetry T) (i : Fin 2)
    (hf : f ∈ Physical.supported n) :
    evaluation (kinBase W) (actR a.z a.y i n d f) =
      a.Qstar i (T.field d f (vacuum (kinBase W))) := by
  let V := kinBase W
  have hv : vec (kinBase W) [] = vacuum V := rfl
  rw [weak_action W (opposite_limit W a i) (a.vacuum i (vacuum V) rfl).2
    (field_adj V d f) (field_at V _ d hf),right_eq,← domainEval_val]
  simp only [actR,Ward.right,δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    map_sub,map_smul,prepend_eval,Ward.adjoint_eval,domainEval_ket,rightTest,hv]

end ChargeLimit.OneField
