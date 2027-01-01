import ChargeLimit.GXInverseJet
import ChargeLimit.GXLift

/-! Assemble the full amplitude-dependent regulator in finite matrices, with no determinant or inverse differentiated by definition. -/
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
abbrev ArrayOp (M I J : Type) := ℝ → ℝ → Mat (M × I) (M × J)
variable {r : ArrayOp M Pol Sc} {s : ArrayOp M Sc Pol}
  {g : ArrayOp M Sc Sc} {t : ArrayOp M Pol Pol}

def ghostOp (r : ArrayOp M Pol Sc) (s : ArrayOp M Sc Pol) (h : ℝ) : ArrayOp M Sc Sc :=
  fun x y => s x y * r x y + (h:ℂ)^2 • (1:Mat (M × Sc) (M × Sc))

def regOp (g : ArrayOp M Sc Sc) (h : ℝ) : ArrayOp M Sc Sc :=
  fun x y => (h:ℂ)^2 • (g x y)⁻¹

def cubeOp (g : ArrayOp M Sc Sc) : ArrayOp M Sc Sc :=
  fun x y => g x y * g x y * g x y

def seriesOp (g : ArrayOp M Sc Sc) : ArrayOp M Sc Sc :=
  fun x y => 1 + g x y + g x y * g x y + cubeOp g x y

def completionOp (r : ArrayOp M Pol Sc) (s : ArrayOp M Sc Pol)
    (g : ArrayOp M Sc Sc) (h : ℝ) : ArrayOp M Pol Pol :=
  let T := regOp g h
  let S := seriesOp T
  fun x y => r x y * S x y * S x y * s x y + (h:ℂ)^2 • copies (cubeOp T x y)

theorem ghost_op (hr : Realizes r (grad l i) p σ h w)
    (hs : Realizes s (grad l i).adj p σ h w) (he : Routes p σ w) :
    Realizes (ghostOp r s h) (ghost l i) p σ h w :=
  (hs.mul hr he (period_grad l i h).adj).add (realizes_unit Sc p σ h w).mass

theorem completion_op (hr : Realizes r (grad l i) p σ h w)
    (hs : Realizes s (grad l i).adj p σ h w)
    (hg : Realizes g (ghost l i) p σ h w) (he : Routes p σ w) (hh : h ≠ 0) :
    Realizes (completionOp r s g h) (completion l i) p σ h w := by
  have ht := hg.regulated he hh
  have hp : Period (regulator l i) h := (period_inverse l i h).mass
  have h₂ := ht.mul ht he hp
  have hc := h₂.mul ht he (hp.mul hp)
  have ha := (((realizes_unit Sc p σ h w).add ht).add h₂).add hc
  have hb := (((period_unit Sc h).add hp).add (hp.mul hp)).add ((hp.mul hp).mul hp)
  have hv := period_grad l i h
  exact (((hr.mul ha he hv).mul ha he (hv.mul hb)).mul hs he ((hv.mul hb).mul hb)).add
    hc.lift.mass

end ChargeLimit.VectorLoop.FiniteDet
