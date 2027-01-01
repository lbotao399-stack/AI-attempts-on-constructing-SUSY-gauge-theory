import ChargeLimit.GRProfile

/-! Sample all four positively stored link origins in a face, and the charged neighbor at the same background. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
open Screening (mesh tone rootOf phaseOf)
open Infrared (z)
variable {a b : Fin 4} {w : Space}
open Screening (Sites part shape)
variable {x : Lattice N} {s : Bool}

def corners (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a b : Fin 4) : Vec :=
  ![link f i t x a, link f i t (x+unitStep a) b,
    link f i t (x+unitStep b) a, link f i t x b]

lemma negative_up (N : ℕ+) (j : Fin 4) (d : ℤ) (x : Lattice N) (a : Fin 4) :
    signal (-FiniteDet.wave N j d) (x + unitStep a) =
      signal (-FiniteDet.wave N j d) x * z 1 (-FiniteDet.wave N j d) a := by
  rw [← wave_neg,signal_up]

theorem corners_eq (N : ℕ+) (i j : Fin 4) (d : ℤ) (s : Bool) (t : ℝ)
    (x : Lattice N) (a b : Fin 4) :
    corners (site N j d s) i t x a b =
      background i 1 (FiniteDet.wave N j d) a b
        ((pathAt s t).2 * signal (FiniteDet.wave N j d) x)
        ((pathAt s t).1 * signal (-FiniteDet.wave N j d) x) := by
  funext p
  fin_cases p <;> simp [corners,link,angle_eq,signal_up,negative_up,background,sample] <;> ring

def R (f : Sites N) (i : Fin 4) (c : Root) (t : ℝ) :
    Mat (Lattice N × Pol) (Lattice N × Sc) :=
  of fun a b => ∑ x, coeff a.1 b.1 x * (1 -
    Complex.exp ((charge c:ℂ) * Complex.I * link f i t x a.2) * z 1 (momentum b.1) a.2)

def W (f : Sites N) (i : Fin 4) (c : Root) (t : ℝ) :
    Mat (Lattice N × Pol) (Lattice N × Pol) :=
  of fun a b => ∑ x, coeff a.1 b.1 x * faces fun k l =>
    hessian (corners f i t x k l) (row c 1 (momentum a.1) a.2 k l)
      (column c 1 (momentum b.1) b.2 k l)

lemma forward_eq (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (s : Bool) (t : ℝ) :
    forward N c i j d (pathAt s t) = R (site N j d s) i c t := by
  ext a b
  simp only [forward,extend,R,of_apply,link,angle_eq,gradPiece,neighbor]

lemma backward_eq (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (s : Bool) (t : ℝ) :
    backward N c i j d (pathAt s t) = (R (site N j d s) i c t)ᴴ := by
  rw [backward,invariant,forward_eq]

lemma wilson_eq (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (s : Bool) (t : ℝ) :
    wilsonOp N c i j d (pathAt s t) = W (site N j d s) i c t := by
  ext a b
  simp only [wilsonOp,extend,W,of_apply,corners_eq,wilsonPiece,wilsonEntry]

end ChargeLimit.VectorLoop.RealWave
