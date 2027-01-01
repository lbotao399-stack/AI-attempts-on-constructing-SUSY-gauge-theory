import ChargeLimit.GDRouting
import ChargeLimit.GDAlias

/-! For a nonzero mass, the exact finite log determinant at fixed colour has the prescribed vector weight and ghost sign. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {σ : Equiv.Perm K} {X Y Z P T : K → Mat I I}
  {x y a b : ℝ}
variable {J : Jet I I} {F : Symbol I} {p : K → Space}
  {u v w : Space} {r h s l : ℝ} {i j : Fin 4}

def sector (l : ℝ) (i : Fin 4) (p : K → Space) (σ : Equiv.Perm K) (h : ℝ) (w : Space)
    (x y : ℝ) :=
  action (vector l i) p σ 1 h w x y / 2 - action (ghost l i) p σ 1 h w x y

lemma half_re (z : ℂ) : (z/2).re = z.re / 2 := by simp

theorem weight (l : ℝ) (i : Fin 4) (hh : h ≠ 0)
    (he : ∀ k, Infrared.z 1 (p (σ k)) = Infrared.z 1 (p k + w)) :
    Mixed (sector l i p σ h w) (∑ k, charged l i 1 h (p k) w) := by
  have hg (k : K) : (vector l i).base 1 h (p k) * vectorInv 1 h (p k) = 1 := by
    rw [vector_flat]
    exact vector_inverse (Or.inl hh)
  have hv := routed (p:=p) (σ:=σ) (F:=vectorInv) (w:=w) hg (fun k => (propagators h (he k)).1)
  have hs := routed (p:=p) (σ:=σ) (F:=scalarInv) (r:=1) (h:=h) (w:=w)
    (J:=ghost l i) (fun _ => scalar_inverse l i (Or.inl hh)) (fun k => (propagators h (he k)).2)
  simp only [charged,Complex.sub_re,half_re,Finset.sum_sub_distrib,← Finset.sum_div]
  exact hv.half.sub hs

end ChargeLimit.VectorLoop.FiniteDet
