import ChargeLimit.AliasRatio
import ChargeLimit.AliasSource

/-! The normalized real solution has precisely the prescribed half-link boundary values. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}

lemma at_anchor (j k l : Fin 4) (t : ℝ) (f : Scalar N) (x : Sites N) :
    green j k l t f (fineSite x) = 2*f x/t + 6*f x/(t+32) + 6*f x/(t+32) + 10*f x/(t+96) := by
  rw [← Whitney.at_root]
  norm_num [green,section_eq,parity,root,line,gap,den,add_assoc]

def trial (j k l : Fin 4) (t : ℝ) (f : Scalar N) := scale t • green j k l t f

lemma halves (h : Wave j t f) (k l : Fin 4) (x : Sites N) :
    trial j k l t f (fineSite x) = f x / 2 := by
  rw [trial,Pi.smul_apply,smul_eq_mul,at_anchor,normal h.pos]

lemma constant (F : Frame i j k l) (h : Wave j t f) (y : Sites (N*2)) :
    trial j k l t f (y + unitStep i) = trial j k l t f y := by
  rw [trial,Pi.smul_apply,Pi.smul_apply,fixed F h]

lemma lap_trial (F : Frame i j k l) (h : Wave j t f) (x : Sites N) (b : Bit) :
    lap (trial j k l t f) (node x b) =
      if live j k l b then ratio t * t * f x else 0 := by
  rw [trial,show lap (scale t • green j k l t f) = scale t • lap (green j k l t f) from
    map_smul (Whitney.operator _) _ _,Pi.smul_apply,smul_eq_mul,source F h,scale]
  split <;> ring

end ChargeLimit.AxialSchur
