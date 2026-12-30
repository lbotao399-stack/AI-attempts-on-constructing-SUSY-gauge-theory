import WilsonPatch.ColorTrace

/-!
# Pass a pair identity to the site sums before evaluating the Slater inputs
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


theorem sum_transform (u v w : State n) (x y : Site n)
    (F : RootColor n → State n → State n) (G : RootColor n → State n →ₗ[ℂ] State n)
    (p : ∀ i j, ⟪u,F i (F j v)⟫_ℂ = ⟪u,G i (G j w)⟫_ℂ)
    (r : (∑ d : Fin 3, ∑ e : Fin 3, G (x,d) (G (y,e) w)) =
      ∑ d : Fin 3, ∑ e : Fin 3, F (x,d) (F (y,e) w)) :
    (∑ d : Fin 3, ∑ e : Fin 3, ⟪u,F (x,d) (F (y,e) v)⟫_ℂ) =
      ∑ d : Fin 3, ∑ e : Fin 3, ⟪u,F (x,d) (F (y,e) w)⟫_ℂ :=
  pair_traces u
    (fun d e => F (x,d) (F (y,e) v))
    (fun d e => G (x,d) (G (y,e) w))
    (fun d e => F (x,d) (F (y,e) w))
    (fun d e => p (x,d) (y,e)) r

theorem insert_transfer (u v w : State n) (f t : Site n → ℝ) (c : ℝ)
    (G : RootColor n → State n →ₗ[ℂ] State n)
    (p : ∀ i j, ⟪u,singleMass i (singleMass j v)⟫_ℂ = ⟪u,G i (G j w)⟫_ℂ)
    (r : ∀ x y, (∑ d : Fin 3, ∑ e : Fin 3, G (x,d) (G (y,e) w)) =
      ∑ d : Fin 3, ∑ e : Fin 3, singleMass (x,d) (singleMass (y,e) w)) :
    barePair u v f t c = barePair u w f t c := by
  rewrite [bare_by_site,bare_by_site]
  exact congrArg (fun s => (c:ℂ)^2*s) (sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => congrArg (fun s => (f x:ℂ)*(t y:ℂ)*s)
      (sum_transform u v w x y singleMass G p (r x y)))

#print axioms XuGap.MagneticGrid.WilsonPatch.sum_transform
#print axioms XuGap.MagneticGrid.WilsonPatch.insert_transfer

end XuGap.MagneticGrid.WilsonPatch
