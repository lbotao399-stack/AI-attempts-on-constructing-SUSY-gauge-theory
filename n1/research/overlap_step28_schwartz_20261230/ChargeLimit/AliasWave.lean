import ChargeLimit.AliasFrame

/-! Scalar axial eigenwaves and the four transverse parity sectors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

structure Wave (j : Fin 4) (t : ℝ) (f : Scalar N) : Prop where
  pos : 0 < t
  fixed : ∀ d, d ≠ j → ∀ x, f (x + unitStep d) = f x
  equation : ∀ x, f (x+unitStep j) + f (x-unitStep j) = (2-t)*f x

lemma Wave.reverse (h : Wave j t f) (hd : d ≠ j) (x : Sites N) : f (x-unitStep d) = f x := by
  exact (h.fixed d hd (x-unitStep d)).symm.trans (congrArg f (sub_add_cancel _ _))

def parity (k l : Fin 4) (s u : ℝ) (b : Bit) :=
  (if b k then s else 1) * (if b l then u else 1)

def gap (s u : ℝ) := 4 - 2*s - 2*u
def den (t r : ℝ) := t + 4*r + r^2

def line (j : Fin 4) (r : ℝ) (f : Scalar N) (x : Sites N) (b : Bool) :=
  if b then f x + f (x+unitStep j) else (2+r)*f x

def sector (j k l : Fin 4) (t s u : ℝ) (f : Scalar N) :=
  Whitney.lookup (fun x b => parity k l s u b *
    line j (gap s u) f x (b j) / den t (gap s u))

lemma section_eq (j k l : Fin 4) (t s u : ℝ) (f : Scalar N) (x : Sites N) (b : Bit) :
    sector j k l t s u f (node x b) =
      parity k l s u b * line j (gap s u) f x (b j) / den t (gap s u) :=
  Whitney.lookup_node _ _ _

lemma Wave.line_plus (h : Wave j t f) (hd : d ≠ j) (r : ℝ) (x : Sites N) (b : Bool) :
    line j r f (x+unitStep d) b = line j r f x b := by
  rw [line,line,add_right_comm x (unitStep d),h.fixed d hd,h.fixed d hd]

lemma Wave.line_minus (h : Wave j t f) (hd : d ≠ j) (r : ℝ) (x : Sites N) (b : Bool) :
    line j r f (x-unitStep d) b = line j r f x b := by
  exact (h.line_plus hd r (x-unitStep d) b).symm.trans
    (congrArg (fun y => line j r f y b) (sub_add_cancel _ _))

end ChargeLimit.AxialSchur
