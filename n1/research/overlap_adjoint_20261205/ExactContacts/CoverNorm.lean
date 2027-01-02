import ExactContacts.NativeTable

/-!
# The uniform bilinear bound with the original zeroth Schwartz seminorms
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

def sizeBound (f g : GoT.Test) :=
  SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g

theorem size_nonneg (f g : GoT.Test) : 0 ≤ sizeBound f g := by unfold sizeBound; positivity

theorem size_bound (f g : GoT.Test) (x y : GoT.E4) : ‖f x*g y‖ ≤ sizeBound f g := by
  rw [norm_mul]
  exact mul_le_mul (SchwartzMap.norm_le_seminorm ℂ f x)
    (SchwartzMap.norm_le_seminorm ℂ g y) (norm_nonneg _) (by positivity)

def budget (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) :=
  (X.Z i N * P.tr.a N)^2 * (sizeBound f g * (96*96)^((X.size N)^4) *
    gaugeIntegral (X.size N) (P.tr.β i N))

theorem budget_nonneg (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) :
    0 ≤ budget X i N f g := mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (size_nonneg _ _) (by positivity)) (gauge_nonneg _ _))

theorem budget_bound (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i) (N : ℕ) :
    ‖numerator X i N (f,g)‖ ≤ budget X i N f g := by
  rw [native_grid s b,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  have w := read_cost (X:=X) (N:=N) (A:=exactGrid (P.tr.β i N)) (B:=fun _ _ => 0)
      (size_nonneg f g) (gauge_nonneg _ _)
      (fun x y => by rw [sub_zero]; exact entry_price (X.lattice N) _ x y) (size_bound f g)
  have z : readout X N f g (fun _ _ => 0) = 0 := by simp [readout]
  rw [z,sub_zero] at w
  exact mul_le_mul_of_nonneg_left w (sq_nonneg _)

theorem uniform_cost (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i)
    (p : 0 ≤ ε) (a : ∀ x y : Point (X.size N),
      |finiteGrid d (P.tr.β i N) x y - exactGrid (P.tr.β i N) x y| ≤
        gaugeIntegral (X.size N) (P.tr.β i N) * ε) :
    ‖finiteNumerator X i N f g d - numerator X i N (f,g)‖ ≤ ε * budget X i N f g := by
  rw [finiteNumerator,native_grid s b,←mul_sub,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (read_cost (size_nonneg _ _)
    (mul_nonneg (gauge_nonneg _ _) p) a (size_bound f g)) (sq_nonneg _)).trans_eq
  unfold budget
  ring

end ExactContacts.Sampling
