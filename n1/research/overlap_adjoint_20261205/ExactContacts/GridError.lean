import ExactContacts.CoveredRead

/-!
# The numerator error on any complex pair and the exact P normalizer
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

def finiteNumerator (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) (d : ℕ) : ℂ :=
  (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) * readout X N f g (finiteGrid d (P.tr.β i N))

def finitePair (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) (d : ℕ) :=
  finiteNumerator X i N f g d / (finiteVacuum (X.size N) d (P.tr.β i N) : ℂ)

theorem numerator_cost (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i)
    (p : 0 ≤ ε) (a : ∀ x y : Point (X.size N),
      |finiteGrid d (P.tr.β i N) x y - ∫ U, linkEntry (P.tr.β i N) x y U ∂linkMeasure (X.size N)| ≤ ε)
    (h : ∀ x y, ‖f x*g y‖ ≤ 2^((X.size N)^4)) :
    ‖finiteNumerator X i N f g d - numerator X i N (f,g)‖ ≤
      (X.Z i N * P.tr.a N)^2 * (coverPrice^((X.size N)^4)*ε) := by
  rw [finiteNumerator,sample_numerator s b (Nat.lt_succ_self _),
    ←mul_sub,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  simp only [funext (fun x => funext (entry_table (X.lattice N) (Nat.lt_succ_self _)
    (P.tr.β i N) x))]
  exact mul_le_mul_of_nonneg_left (read_error p a h) (sq_nonneg _)

theorem discount {x y C D R H : ℝ} {v : ℕ} (p : 0 ≤ x) (a : x ≤ C^v*y)
    (c : 1 ≤ C) (b : D*C ≤ R) (u : 0 ≤ D)
    (s : 0 ≤ ε) (e : R^v * ε ≤ H) :
    D^v*(x*ε) ≤ H*y := by
  have j := zero_lt_one.trans_le c
  have r := nonneg_of_mul_nonneg_right (p.trans a) (pow_pos j v)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a s) (pow_nonneg u v)).trans
  have z := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg u j.le) b v) s).trans e
  rw [mul_pow] at z
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right z r)

end ExactContacts.Sampling
