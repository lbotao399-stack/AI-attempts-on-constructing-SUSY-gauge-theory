import EbPClaim
import SlbRates

/-! The per-word constants and exceptional initial dyadic powers are kept
inside the growth witness. The cost used later is independent of the word. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open OsReflection SlabCoefficients
namespace SlabDensity
variable {I : Type} {G : I → I → ℂ} {a b : Pair I} {R Q : ℝ}

theorem Board.rate (r : Board G a R) : 0 ≤ R := by
  obtain ⟨C,ρ,u,v,e,_⟩ := r.2
  exact (mul_nonneg (zero_le_one.trans u) v).trans e

theorem Board.growth (r : Board G a R) : SlabFields.Growth G a.A a.D R := by
  obtain ⟨C,ρ,u,v,e,p⟩ := r.2
  intro i
  obtain ⟨L,l,t⟩ := p i
  refine ⟨L * C^2,?_⟩
  filter_upwards [t] with j q
  obtain ⟨m,h,f⟩ := q
  refine f.trans ((SlabFields.cost l u v h).trans ?_)
  have z := mul_nonneg (zero_le_one.trans u) v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ z e 2) _) (by positivity)

theorem Board.summand_valid (r : Board G a R) {s h : ℝ≥0} (u : 0 < s) (d : 0 < h)
    (c : ℂ) (i j : ℕ) : Valid G (summand a s h R c i j) := by
  exact ⟨r.rate,show 0 < split s i by unfold split;positivity,
    show 0 < split s j by unfold split;positivity,d,r.1,r.growth⟩

theorem valid (p : Board G a R) (q : Board G b Q) {s h : ℝ≥0} (u : 0 < s) (d : 0 < h) (J : ℕ) :
    ∀ i, Valid G (terms a b s h R Q J i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [terms,Fin.cases_zero] using p.summand_valid u d 1 0 0
  | succ i =>
    simpa only [terms,Fin.cases_succ] using q.summand_valid u d (signed J i) i (J-i.val)

theorem same (G : I → I → ℂ) (C : ℝ≥0 → I → I) (a b : Pair I) (s h : ℝ≥0)
    (R Q : ℝ) (J : ℕ) (j i : I) :
    (∑ k, value G C (terms a b s h R Q J k) j i) = density G C a b s h J j i := by
  unfold density
  apply Finset.sum_congr rfl
  intro k _
  cases k using Fin.cases with
  | zero => rfl
  | succ r => rfl

#print axioms SlabDensity.Board.rate
#print axioms SlabDensity.Board.growth
#print axioms SlabDensity.Board.summand_valid
#print axioms SlabDensity.valid
#print axioms SlabDensity.same
end SlabDensity
