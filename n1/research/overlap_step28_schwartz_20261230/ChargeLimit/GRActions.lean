import ChargeLimit.GRKernel

/-! Complex generating matrices specializing to the full finite-volume background operators on the independent real plane. -/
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

def scalar (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (z : Pair) :=
  backward N c i j d z * forward N c i j d z +
    (h:ℂ)^2 • (1 : Mat (Lattice N × Sc) (Lattice N × Sc))

def regulate (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (z : Pair) :=
  (h:ℂ)^2 • (scalar N c i j h d z)⁻¹

def tensor (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (z : Pair) :=
  let T := regulate N c i j h d z
  let S := 1 + T + T*T + T*T*T
  wilsonOp N c i j d z + (forward N c i j d z * S * S * backward N c i j d z +
    (h:ℂ)^2 • copies (T*T*T))

def sector (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (z : Pair) :=
  relative (tensor N c i j h d) z / 2 - relative (scalar N c i j h d) z

def generating (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) (z : Pair) :=
  ∑ c, sector N c i j h d z

lemma scalar_re (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (x y : ℝ) :
    scalar N c i j h d (x,y) = ghostMatrix N c i j h d x y := by
  rw [scalar,backward_re,forward_re]
  rfl

lemma tensor_re (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (x y : ℝ) :
    tensor N c i j h d (x,y) = vectorMatrix N c i j h d x y := by
  simp only [tensor,regulate,scalar_re,forward_re,backward_re]
  rfl

lemma nonzero (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    (scalar N c i j h d 0).det ≠ 0 ∧ (tensor N c i j h d 0).det ≠ 0 := by
  have he := FiniteDet.nonzero N c i j hh d
  rw [← scalar_re,← tensor_re,Complex.ofReal_zero] at he
  exact he

end ChargeLimit.VectorLoop.RealWave
