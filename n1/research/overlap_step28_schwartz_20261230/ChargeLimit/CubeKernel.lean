import ChargeLimit.CubeTriple

/-! A row is specified on all ordered curvature indices. Alternation
and the output projection recover the 192 independent coefficients
before the six rotation constraints. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}

abbrev Kernel := Fin 4 → Fin 4 → Fin 4 → Mat

def Moves (A : Kernel) (i j : Fin 4) := ∀ μ r s,
  turn i j * A μ r s =
    orient i μ r s • (A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) *
      turn i j)

structure Current (c : Bool) (A : Kernel) : Prop where
  skew : ∀ μ r s, A μ s r = -A μ r s
  chiral : ∀ μ r s, proj c * A μ r s = A μ r s
  move : ∀ i j : Fin 4, i < j → Moves A i j

variable {A B : Kernel}

lemma Current.zero (h : Current c A) (μ r : Fin 4) : A μ r r = 0 := by
  have e := h.skew μ r r
  have h2 : (2:ℂ) • A μ r r = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp h2).resolve_left (two_ne_zero' ℂ)

def reduced (A : Kernel) : Kernel := fun μ r s => A μ r s * back μ r s

lemma reduce_cancel (A : Kernel) (μ r s : Fin 4) :
    reduced A μ r s * tri μ r s = A μ r s := by
  rw [reduced,Matrix.mul_assoc,back_tri,Matrix.mul_one]

lemma Current.reduce_proj (h : Current c A) (μ r s : Fin 4) :
    proj c * reduced A μ r s = reduced A μ r s := by
  rw [reduced,← Matrix.mul_assoc,h.chiral]

lemma Current.reduce_swap (h : Current c A) (μ r s : Fin 4) :
    reduced A μ s r = reduced A μ r s := by
  by_cases he : r = s
  · rw [he]
  rw [reduced,reduced,h.skew μ r s,back_swap he,neg_mul_neg]

theorem Current.reduce_move (h : Current c A) (hij : i < j) (μ r s : Fin 4) :
    turn i j * reduced A μ r s =
      reduced A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) * turn i j := by
  rw [reduced,reduced,← Matrix.mul_assoc,h.move i j hij μ r s,Matrix.smul_mul,
    Matrix.mul_assoc,turn_back hij.ne,Matrix.mul_smul,smul_smul,orient_sq,one_smul,
    Matrix.mul_assoc]

end ChargeLimit.Cube
