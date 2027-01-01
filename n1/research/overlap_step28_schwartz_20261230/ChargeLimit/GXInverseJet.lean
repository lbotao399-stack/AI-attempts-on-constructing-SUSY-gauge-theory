import ChargeLimit.GXComposition
import ChargeLimit.GXInverse
import ChargeLimit.GXWeights

/-! The exact finite torus inverse satisfies the inverse insertion law, including the two mixed products. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}
variable {P : Jet I I} {F : Symbol I} {f : ℝ → ℝ → Mat (M × I) (M × I)}

lemma Realizes.inv [DecidableEq I] (hf : Realizes f P p σ h w) (he : Routes p σ w)
    (hp : Period P h) (hi : ∀ u, P.base 1 h u * F 1 h u = 1) :
    Realizes (fun x y => (f x y)⁻¹) (inverseJet P F) p σ h w := by
  have hd (u v : Space) := inverse_rules (hi u) (w:=v) (hi (u+v))
  have ht (τ : Equiv.Perm M) (v : Space) :
      move (P.mul (inverseJet P F)) p τ h v = 0 := by
    simp only [move,fun u => (hd u v).2.1,slot_zero]
  apply Data2.inverse hf
  · rw [flat_mul]
    simp only [flat,fun u => (hd u w).1,slot_one]
  · rw [move_mul he.rev hp,ht]
  · rw [move_mul he hp,ht]
  rw [pair_mul he hp]
  simp only [pair,fun u => (hd u w).2.2,slot_zero]

lemma Realizes.regulated {g : ℝ → ℝ → Mat (M × Sc) (M × Sc)}
    (hg : Realizes g (ghost l i) p σ h w) (he : Routes p σ w) (hh : h ≠ 0) :
    Realizes (fun x y => (h:ℂ)^2 • (g x y)⁻¹) (regulator l i) p σ h w :=
  (hg.inv he (period_ghost ..) (F:=scalarInv) (fun _ => scalar_inverse _ _ (Or.inl hh))).mass

end ChargeLimit.VectorLoop.FiniteDet
