import ChargeLimit.ConeSymbols
import ChargeLimit.StepSpectrum

/-! Functional calculus of finite Euclidean steps and the induced
tube action. The algebra consists of continuous functions on the
closed cone with one point at infinity. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

open ConeSymbols

abbrev Calculus (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :=
  Symbols →⋆ₐ[ℂ] EndOp E

def Represents (J : ℝ → Three → EndOp E) (ρ : Calculus E) : Prop :=
  ∀ t, 0 < t → ∀ a, ρ (wave (tick t + locate a)) = J t a

namespace Equations
variable (h : Equations J) (hD : Difference J)

def lift : Symbols →⋆ₐ[ℂ] h.algebra :=
  (gelfandStarTransform h.algebra).symm.toStarAlgHom.comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ (h.spectrum hD))

lemma lift_val (f : Symbols) (φ : h.Character) :
    φ (h.lift hD f) = f (h.read hD φ) :=
  DFunLike.congr_fun ((gelfandStarTransform h.algebra).apply_symm_apply
    (f.comp (h.spectrum hD))) φ

def calculus : Calculus E := h.algebra.subtype.comp (h.lift hD)

theorem represents : Represents J (h.calculus hD) := by
  intro t ht a
  have he : h.lift hD (wave (tick t + locate a)) = h.step t a := by
    refine Comparisons.ext fun φ => ?_
    rw [h.lift_val,ConeSymbols.value (spatial_future ht a),h.reads hD φ ht]
  exact (congrArg Subtype.val he).trans (h.val ht a)

end Equations

def Calculus.action (ρ : Calculus E) : Symbols →L[ℂ] EndOp E :=
  ρ.toAlgHom.toLinearMap.mkContinuous 1 fun f =>
    (NonUnitalStarAlgHom.norm_apply_le ρ f).trans_eq (one_mul _).symm

def Calculus.flow (ρ : Calculus E) : Flow E where
  act z := ρ (wave z)
  holomorphic := ρ.action.differentiable.comp_differentiableOn ConeSymbols.differentiable
  contract _ hz := (NonUnitalStarAlgHom.norm_apply_le ρ _).trans (ConeSymbols.norm hz)
  join z hz w hw := by rw [ConeSymbols.mul hz hw,map_mul]

def Matches (J : ℝ → Three → EndOp E) (K : Flow E) :=
  ∀ t, 0 < t → ∀ a, K.spatial t a = J t a

theorem Represents.matches {ρ : Calculus E} (h : Represents J ρ) : Matches J ρ.flow := h

lemma Matches.nondegenerate (m : Matches J K) (h : Equations J) : Nondegenerate K := by
  apply top_unique
  intro v _
  change Tendsto (fun s => K.act (tick s) v) (𝓝[>] 0) (𝓝 v)
  refine (h.recover v).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [← m _ ht 0,Flow.spatial,locate_zero,add_zero]

theorem Matches.difference (m : Matches J K) (h : Equations J) : Difference J := by
  intro t ht a ha v
  rw [← m t ht,← m t ht]
  exact (m.nondegenerate h).difference t ht a ha v

end ChargeLimit.Heat
