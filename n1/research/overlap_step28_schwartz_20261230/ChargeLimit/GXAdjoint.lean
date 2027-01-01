import ChargeLimit.GXComposition
import ChargeLimit.GXWeights

/-! Adjoints in the complexified two-wave calculation reverse the external frequency. The gradient contact is symmetric. -/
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
variable {P : Jet I J} {Q : Jet J K}
  {f : ℝ → ℝ → Mat (M × I) (M × J)} {g : ℝ → ℝ → Mat (M × J) (M × K)}

omit [Fintype I] [Fintype J] [Fintype M] in
lemma slot_adj (σ : Equiv.Perm M) (X : M → Mat I J) :
    (slot σ.symm X)ᴴ = slot σ (fun k => (X (σ k))ᴴ) := by
  ext a b
  by_cases he : a.1 = σ b.1
  · simp [slot,he]
  simp [slot,← Equiv.apply_eq_iff_eq_symm_apply,he,Ne.symm he]

omit [Fintype I] [Fintype J] [Fintype M] in
lemma move_adj (he : Routes p σ w) (hp : Period P h) :
    (move P p σ.symm h (-w))ᴴ = move P.adj p σ h w := by
  simp only [move,slot_adj,Jet.adj,hp.hop (he _)]

lemma gradient_dual {r : ℝ → ℝ → Mat (M × Pol) (M × Sc)}
    (hr : Realizes r (grad l i) p σ.symm h (-w)) (he : Routes p σ w) :
    Realizes (fun x y => (r x y)ᴴ) (grad l i).adj p σ h w := by
  have hh := Data2.adj hr
  have hp := period_grad l i h
  rw [move_adj he.rev hp,move_adj he hp] at hh
  have heq (X : M → Mat Pol Sc) :
      (slot (Equiv.refl M) X)ᴴ = slot (Equiv.refl M) (fun k => (X k)ᴴ) :=
    slot_adj (Equiv.refl M) X
  simp only [flat,pair,heq] at hh
  exact hh

end ChargeLimit.VectorLoop.FiniteDet
