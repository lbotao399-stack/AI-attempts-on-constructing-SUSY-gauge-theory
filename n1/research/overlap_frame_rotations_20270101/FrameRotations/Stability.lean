import FrameRotations.Columns
import Mathlib.Analysis.Normed.Ring.Units

/-! Passing to the inverse change of coordinates in operator norm. The norm is only used on the given finite-dimensional free space. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem norm_limit {f : ℕ → W →L[ℂ] W} {A : W →L[ℂ] W}
    (h : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (A x))) :
    Tendsto f atTop (𝓝 A) := by
  let b := Module.finBasis ℂ W
  let r j := ContinuousLinearMap.smulRightL ℂ W W (b.coord j).toContinuousLinearMap
  have e (B : W →L[ℂ] W) : B = ∑ j, r j (B (b j)) := by
    ext x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  have k : (fun i => f i) = fun i => ∑ j, r j (f i (b j)) := funext fun i => e (f i)
  rw [e A,show f = _ from k]
  exact tendsto_finset_sum _ fun j _ => ((r j).continuous.tendsto _).comp (h _)

theorem backwards {C : ℕ → W ≃ₗ[ℂ] W}
    (h : ∀ x, Tendsto (fun i => C i x) atTop (𝓝 x)) (x : W) :
    Tendsto (fun i => (C i).symm x) atTop (𝓝 x) := by
  let U (i) := (C i).toContinuousLinearEquiv.toUnit
  have u : Tendsto (fun i => (U i : W →L[ℂ] W)) atTop (𝓝 (1 : W →L[ℂ] W)) :=
    norm_limit h
  have a := (NormedRing.inverse_continuousAt (1 : (W →L[ℂ] W)ˣ)).tendsto.comp u
  have b : Tendsto (fun i => (↑((U i)⁻¹) : W →L[ℂ] W)) atTop (𝓝 (1 : W →L[ℂ] W)) := by
    simpa only [Function.comp_def,Ring.inverse_unit,inv_one,Units.val_one,Ring.inverse_one] using a
  exact ((ContinuousLinearMap.apply ℂ W x).continuous.tendsto _).comp b

end FrameRotations

#print axioms FrameRotations.norm_limit
#print axioms FrameRotations.backwards
