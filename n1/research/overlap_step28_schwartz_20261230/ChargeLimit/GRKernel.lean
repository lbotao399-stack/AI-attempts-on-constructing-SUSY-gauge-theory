import ChargeLimit.GRMatrix

/-! Extend the local kernels and the reversed gradient to independent complex modes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
variable {A B : Type}

def extend (N : ℕ+) (j : Fin 4) (d : ℤ) (G : Piece A B) (z : Pair) :
    Mat (Lattice N × A) (Lattice N × B) :=
  of fun a b => ∑ p, coeff a.1 b.1 p *
    G (momentum a.1) (momentum b.1) (FiniteDet.wave N j d) a.2 b.2
      (z.2 * signal (FiniteDet.wave N j d) p) (z.1 * signal (-FiniteDet.wave N j d) p)

def reflect (z : Pair) : Pair := (conj z.2,conj z.1)
def forward (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) :=
  extend N j d (gradPiece c i)
def backward (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (z : Pair) :=
  (forward N c i j d (reflect z))ᴴ
def wilsonOp (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) :=
  extend N j d (wilsonPiece c i)

lemma forward_s (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Twice (forward N c i j d) := by
  intro a b
  simp only [forward,extend,of_apply,gradPiece,neighbor]
  fun_prop

lemma backward_s (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Twice (backward N c i j d) := by
  intro a b
  simp only [backward,forward,reflect,extend,conjTranspose_apply,of_apply,gradPiece,neighbor,
    Complex.star_def,map_sum,map_mul,map_sub,map_add,← Complex.exp_conj,starRingEnd_self_apply]
  fun_prop

lemma wilson_s (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) : Twice (wilsonOp N c i j d) := by
  intro a b
  simp only [wilsonOp,extend,of_apply,wilsonPiece,entry_eq,entry,faces,kernel,
    multiplier,VectorLoop.wave,factor]
  fun_prop

lemma forward_re (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (x y : ℝ) :
    forward N c i j d (x,y) = gradient N c i j d x y := rfl

lemma backward_re (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) (x y : ℝ) :
    backward N c i j d (x,y) = FiniteDet.reverse N c i j d x y := by
  simp only [backward,reflect,Complex.conj_ofReal,forward_re,FiniteDet.reverse]

end ChargeLimit.VectorLoop.RealWave
