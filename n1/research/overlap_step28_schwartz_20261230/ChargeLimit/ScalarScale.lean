import ChargeLimit.MinorWords

/-! Relate an additive source to the standard comparison mass.
The Pfaffian scales with exactly half the number of components. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

open scoped Matrix

def pairsCount (N : ℕ+) := Fintype.card (Lattice N × Fin 3 × Bool)

lemma size_eq (N : ℕ+) : Fintype.card (Component N) = pairsCount N * 2 := by
  rw [← Fintype.card_congr (pairs N),Fintype.card_prod,Fintype.card_bool]
  rfl

theorem scaled_pf (A : FieldOp N) (z : ℂ) :
    pfaffian (pairs N) (z • A) = z^(pairsCount N) * pfaffian (pairs N) A := by
  simp only [pfaffian,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Finset.mul_sum,pairsCount]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

def mass (x : ℝ) := x/(1+x)

lemma range (hx : 0 ≤ x) : mass x ∈ Set.Icc (0:ℝ) 1 := by
  unfold mass
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma strict (hx : 0 < x) : 0 < mass x := by unfold mass; positivity

def matrix (cut : Lattice N) (V : GaugeField N) := Contact.C N * overlap cut V

theorem rescale (cut : Lattice N) (V : GaugeField N) (hx : 0 ≤ x) :
    matrix cut V + (x:ℂ) • Contact.C N =
      ((↑(1+x:ℝ)):ℂ) • (Contact.C N * massive cut V (mass x)) := by
  have h : 1+x ≠ 0 := by positivity
  have hs : (1+x)*mass x = x := by unfold mass; field_simp
  have he : (1+x)*(1-mass x) = 1 := by rw [mul_sub,mul_one,hs]; ring
  rw [matrix,Complex.coe_smul,Complex.coe_smul,← mul_smul_comm,massive,smul_add,smul_smul,
    smul_smul,hs,he,one_smul,Matrix.mul_add,mul_smul_comm,Matrix.mul_one,add_comm]

theorem source_pf (cut : Lattice N) (h : Regular V) (hx : 0 ≤ x) :
    berezin (gaussian (matrix cut V + (x:ℂ) • Contact.C N)) / massIntegral N =
      (↑((1+x)^pairsCount N):ℂ) * gluinoIntegral cut V (mass x) 0 := by
  rw [rescale _ _ hx]
  have ha : (Contact.C N * massive cut V (mass x))ᵀ =
      -(Contact.C N * massive cut V (mass x)) := massive_skew cut V h _
  rw [Minor.orientation (by rw [Matrix.transpose_smul,ha,smul_neg]),scaled_pf,gluinoIntegral,
    add_zero,mul_div_assoc,Complex.ofReal_pow]

end ChargeLimit.ScalarMass
