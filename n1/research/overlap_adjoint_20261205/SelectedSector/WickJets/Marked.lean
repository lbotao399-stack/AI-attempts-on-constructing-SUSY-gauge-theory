import WickJets.Reprice
import SignedRows.RoutedMatrices
import SignedRows.SquareSums

/-! Pathwise bounds may grow polynomially in actual length. Spend a fixed amount of the spare exponent to obtain the original uniform row hypothesis. Recompute length classes at the remaining rate. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
open SignedRows ActualFiniteSU2OverlapU01

structure Marked (A : Entry Ω α) (K : ℕ) (u : E) (D : ℝ) (p : ℕ) where
  value : Ω → A.Path → E → ℂ
  original : ∀ z t, value z t u = A.value z t
  measured : ∀ t a, Measurable (fun z => value z t a)
  bound : ∀ z t a, priced K a (D*(1+A.length t)^p) (A.bound t) (value z t)

variable {p : ℕ} {ε : ℝ} (h : β ≤ α) (hε : 0 < ε)
    (gap : ((p*K:ℕ):ℝ) * ε ≤ α-β) (hd : 0 ≤ D)

def Marked.vary {A : Entry Ω α} (V : Marked A K u D p) :
    Variation (lower A h) K u (D*(1+ε⁻¹)^p) where
  value := V.value
  original := V.original
  measured := V.measured
  bound z t a := by
    have hv := V.bound z t a
    refine ⟨hv.1,fun j hj => (hv.2 j hj).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (absorb hε gap (A.len t) hd hj) (A.nn t)).trans_eq
      (mul_assoc _ _ _)

def markedFamily {A : Paths Ω α I Y} (V : ∀ i j, Marked (A.get i j) K u D p) :
    family (reduce A h) K u (D*(1+ε⁻¹)^p) :=
  fun i j => Marked.vary h hε gap hd (V i j)

omit [MeasurableSpace Ω] in
theorem reduce_routes {m : ℕ} [NeZero m] {A : Paths Ω α I Y}
    {U : Ω → Config m} {X : I → Site m} {Z : Y → Site m} (r : routes U X Z A) :
    routes U X Z (reduce A h) := r

omit [MeasurableSpace Ω] in
theorem reduce_square [Fintype Y] {A : Paths Ω α I Y} {s : ℝ} (r : squareRows A.price s) :
    squareRows (reduce A h).price s := by
  rw [reduce_price]
  exact r

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Marked
#print axioms XuGap.WickJets.Marked.vary
#print axioms XuGap.WickJets.markedFamily
#print axioms XuGap.WickJets.reduce_routes
#print axioms XuGap.WickJets.reduce_square
