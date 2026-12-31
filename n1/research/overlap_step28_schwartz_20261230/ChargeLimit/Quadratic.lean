import ChargeLimit.Mix
import ChargeLimit.EnergyDensity
import ChargeLimit.Reality

/-! The local vacuum reading is a positive semidefinite quadratic form
in the mixing coefficients, even away from the conservation locus. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical.Cells

def quad (a b c d : ℂ) (x : Fit) : ℂ :=
  x 0 * star (x 0) * a + x 0 * star (x 1) * b +
    x 1 * star (x 0) * c + x 1 * star (x 1) * d

variable {T : QuantumTheory} (V : Kinematics T)

lemma anti_expansion (J L K M : Op T) (z y : ℂ) :
    anti V (z • J + y • L) (star z • K + star y • M) =
      z * star z * anti V J K + z * star y * anti V J M +
      y * star z * anti V L K + y * star y * anti V L M := by
  rw [anti_symm,map_add,map_smul,map_smul,anti_symm V _ J,anti_symm V _ L]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem reading_quad (α : Fin 2) :
    ∃ a b c d, ∀ x : Fit,
      reading (currents V (x 0) (x 1) α) V = (quad a b c d x).re := by
  let i := Fin.castAdd 2 α
  let J := T.supercurrent 1 0 3 i (standard 11)
  let L := T.supercurrent 0 1 3 i (standard 11)
  let K := currentStar T 1 0 3 i (tile standard)
  let M := currentStar T 0 1 3 i (tile standard)
  refine ⟨anti V J K,anti V J M,anti V L K,anti V L M,fun x => ?_⟩
  rw [← coefficient_diag,coefficient,responseValue_eq,split_current T (x 0) (x 1),
    split_star T (x 0) (x 1),anti_expansion]
  rfl

def costTrace (x : Fit) : ℝ := trace V (x 0) (x 1)

lemma trace_quad : ∃ a b c d, ∀ x, costTrace V x = (quad a b c d x).re := by
  obtain ⟨a,b,c,d,h⟩ := reading_quad V 0
  obtain ⟨e,f,g,i,k⟩ := reading_quad V 1
  refine ⟨a+e,b+f,c+g,d+i,fun x => ?_⟩
  rw [costTrace,trace,Fin.sum_univ_two,h,k,← Complex.add_re]
  congr 1
  unfold quad
  ring

theorem trace_continuous : Continuous (costTrace V) := by
  obtain ⟨a,b,c,d,h⟩ := trace_quad V
  rw [show costTrace V = fun x => (quad a b c d x).re from funext h]
  unfold quad
  fun_prop

theorem trace_smul (x : Fit) (r : ℂ) : costTrace V (r • x) = ‖r‖ ^ 2 * costTrace V x := by
  obtain ⟨a,b,c,d,h⟩ := trace_quad V
  have he : quad a b c d (r • x) = (↑(‖r‖ ^ 2 : ℝ) : ℂ) * quad a b c d x := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [quad,Pi.smul_apply,smul_eq_mul,star_mul',Complex.star_def]
    ring
  rw [h,h,he,Complex.re_ofReal_mul]

lemma trace_line (x y : Fit) (r : ℝ) :
    costTrace V (x + (r:ℂ) • y) = costTrace V x +
      r * (costTrace V (x+y) - costTrace V x - costTrace V y) + r^2 * costTrace V y := by
  obtain ⟨a,b,c,d,h⟩ := trace_quad V
  have he : quad a b c d (x + (r:ℂ) • y) = quad a b c d x +
      (r:ℂ) * (quad a b c d (x+y) - quad a b c d x - quad a b c d y) +
      (↑(r^2 : ℝ) : ℂ) * quad a b c d y := by
    simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',
      Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  simp only [h,he,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re]

private lemma flat {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ a + r * (b-a)) : b = a := by
  by_contra hn
  have he := h (-((a+1)/(b-a)))
  rw [neg_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at he
  linarith

theorem trace_invisible (x y : Fit) (hy : costTrace V y = 0) (t : ℂ) :
    costTrace V (x + t • y) = costTrace V x := by
  have ht : costTrace V (t • y) = 0 := by rw [trace_smul,hy,mul_zero]
  apply flat
  intro r
  have h := trace_line V x (t • y) r
  rw [ht,mul_zero,add_zero,sub_zero] at h
  rw [← h]
  exact trace_nonneg _ _ _

end ChargeLimit.Physical.Cells
