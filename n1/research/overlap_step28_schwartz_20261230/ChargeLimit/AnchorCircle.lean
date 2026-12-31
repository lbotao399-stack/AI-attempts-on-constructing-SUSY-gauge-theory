import ChargeLimit.OneFieldRead

/-! Each individual clause has a phase-invariant zero set, including those tested on the vacuum before the spectral construction. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {B : TestFamily} {m : Word → ℂ}

lemma unit_zero {P : Monomials.Formula} (h : Monomials.Shape P) {t : ℂ} (ht : ‖t‖ = 1)
    (x : Fit) : P ((t • x) 0) ((t • x) 1) ((t • x) 2) 1 = 0 ↔ P (x 0) (x 1) (x 2) 1 = 0 := by
  have hn : t ≠ 0 := norm_ne_zero_iff.mp (ht ▸ one_ne_zero)
  have hh : t * star t = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht]
    norm_num
  cases h with
  | first a b c =>
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show t * x 0 * a + t * x 1 * b - t * x 2 * c =
      t * (x 0 * a + x 1 * b - x 2 * c) by ring,mul_eq_zero]
    simp only [hn,false_or]
  | second a b c =>
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show t*x 0*(t*x 0)*a + t*x 0*(t*x 1)*b + t*x 1*(t*x 1)*c =
      t^2 * (x 0*x 0*a + x 0*x 1*b + x 1*x 1*c) by ring,mul_eq_zero]
    simp only [pow_ne_zero 2 hn,false_or]
  | mixed a b c d e =>
    have he (u v : ℂ) : t*u*star (t*v) = u*star v := by
      rw [star_mul',show t*u*(star t*star v) = t*star t*(u*star v) by ring,hh,one_mul]
    simp only [Pi.smul_apply,smul_eq_mul,he]

theorem phase_zero (hl : LocalMoments m) {t : ℂ} (ht : ‖t‖ = 1)
    (c : Clause B) (x : Fit) :
    atFit m c (t • x) = 0 ↔ atFit m c x = 0 := by
  obtain ⟨T,W,_,hm⟩ := model hl
  rw [← hm,atFit,atFit,read_zero W,read_zero W]
  exact forall_congr' fun v => unit_zero (shape _ (c,v)).shape ht x

end ChargeLimit.Stability
