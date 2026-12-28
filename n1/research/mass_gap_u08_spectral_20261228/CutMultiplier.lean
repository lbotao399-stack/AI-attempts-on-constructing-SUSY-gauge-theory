import XuGap.SharpPair

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Sharp cuts and bounded spectral profiles

The scale δ is a lower bound on singular height, not on its square.
The sharp high part includes equality. A smooth multiplier is allowed
to extend to arbitrarily small positive heights with linear taper.
-/

structure CutProfile (S : Finset ℝ) (w : ℝ → ℂ) (H K : ℝ) : Prop where
  positive : ∀ s ∈ S, 0 < s
  bound : 0 ≤ H
  slope : 0 ≤ K
  cap : ∀ s ∈ S, ‖w s‖ ≤ H
  taper : ∀ s ∈ S, ‖w s‖ ≤ K * Real.sqrt s

def highSlice (S : Finset ℝ) (δ : ℝ) := S.filter fun s => δ ≤ Real.sqrt s

def lowSlice (S : Finset ℝ) (δ : ℝ) := S.filter fun s => Real.sqrt s < δ

theorem sharp_profile (S : Finset ℝ) {δ : ℝ} (hd : 0 < δ) :
    CutProfile (highSlice S δ) (fun _ => 1) 1 δ⁻¹ := by
  refine ⟨?_,zero_le_one,inv_nonneg.mpr hd.le,?_,?_⟩
  · intro s hs
    exact Real.sqrt_pos.mp (hd.trans_le (mem_filter.mp hs).2)
  · intro s _
    rw [norm_one]
  · intro s hs
    rw [norm_one,← div_eq_inv_mul,one_le_div hd]
    exact (mem_filter.mp hs).2

theorem cut_complement {M : Type} [AddCommMonoid M] (S : Finset ℝ)
    (δ : ℝ) (F : ℝ → M) :
    ∑ s ∈ lowSlice S δ, F s + ∑ s ∈ highSlice S δ, F s = ∑ s ∈ S, F s := by
  simpa only [lowSlice,highSlice,not_lt] using
    sum_filter_add_sum_filter_not S (fun s => Real.sqrt s < δ) F

variable {n : ℕ} [NeZero n] {U : Config n} {β H K : ℝ} {S : Finset ℝ} {w : ℝ → ℂ}

theorem profile_line (ha : gaugeDensity β U ≠ 0) (m : CutProfile S w H K)
    (x y : Test (Slot n)) :
    ∑ s ∈ S, ‖w s * lineAt U s x y‖ ≤ K * (rowLength x * rowLength y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (line_variation ha m.positive x y) m.slope)
  rw [mul_sum]
  refine sum_le_sum fun s h => ?_
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (m.taper s h) (norm_nonneg _)

theorem sharp_line (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ) {δ : ℝ} (hd : 0 < δ)
    (x y : Test (Slot n)) :
    ∑ s ∈ highSlice S δ, ‖lineAt U s x y‖ ≤ (rowLength x * rowLength y) / δ := by
  simpa only [one_mul,div_eq_inv_mul] using profile_line ha (sharp_profile S hd) x y

theorem sharp_contact_split (p : Resolves U S) (δ : ℝ) (x y : Test (Slot n)) :
    ∑ s ∈ lowSlice S δ, contactAt U s x y + ∑ s ∈ highSlice S δ, contactAt U s x y =
      (x ᵥ* (-charge)) ⬝ᵥ y := by
  rw [cut_complement]
  simp only [contactAt,contactAtom]
  have t := row_sum_metric S (fun s => x ᵥ* (atom U s * (-charge))) (conjugated y)
  rw [← row_mul_sum,← Finset.sum_mul,p.2,one_mul] at t
  simpa only [rowMetric,conjugated_twice] using t.symm

#print axioms XuGap.OriginalMeasure.Occupied.sharp_profile
#print axioms XuGap.OriginalMeasure.Occupied.cut_complement
#print axioms XuGap.OriginalMeasure.Occupied.profile_line
#print axioms XuGap.OriginalMeasure.Occupied.sharp_line
#print axioms XuGap.OriginalMeasure.Occupied.sharp_contact_split

end XuGap.OriginalMeasure.Occupied
