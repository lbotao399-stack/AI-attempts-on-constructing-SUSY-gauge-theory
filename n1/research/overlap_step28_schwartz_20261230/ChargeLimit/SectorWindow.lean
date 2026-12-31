import ChargeLimit.SectorResolution

/-! On the admissible index window, use only multiples of four
and angles in a single quarter period. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap

lemma multiple (hw : IndexWindow N c) (h : weighted β c (letters Z l x) U ≠ 0) :
    ∃ j : ℤ, index U = ↑(4*j) := by
  have hn : wilsonWeight β c U ≠ 0 := by
    intro he
    simp [weighted,he] at h
  obtain ⟨_,j,hj⟩ := hw β U hn
  exact ⟨j,by rw [index,hj]; push_cast; rfl⟩

lemma measured_zero (hw : IndexWindow N c) (β : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) {j : ℤ} (hj : ¬ (4:ℤ) ∣ j) :
    measured β c (pick j) Z l x = 0 := by
  have he (U : GaugeField (N*2)) : pick j (index U) * weighted β c (letters Z l x) U = 0 := by
    by_cases h : weighted β c (letters Z l x) U = 0
    · rw [h,mul_zero]
    obtain ⟨m,hm⟩ := multiple hw h
    have hn : (4:ℤ)*m ≠ j := fun e => hj ⟨m,e.symm⟩
    rw [hm,pick,if_neg (by exact_mod_cast hn),zero_mul]
  simp only [measured,he,integral_zero,zero_div]

def shortCount (k : ℕ) := 2*(k/2)+1
def shortAngle (k n : ℕ) := angle (shortCount k) n / 4

lemma short_pos (k : ℕ) : 0 < shortCount k := by unfold shortCount; omega
lemma short_le (k : ℕ) : shortCount k ≤ k+1 := by unfold shortCount; omega

lemma reduced_phase (k n : ℕ) (q : ℤ) :
    phase (shortAngle k n) ((4*q:ℤ):ℂ) = phase (angle (shortCount k) n) q := by
  rw [phase,phase,shortAngle]
  push_cast
  congr 1
  ring

lemma short_orthogonal {j q : ℤ} (hj : |j| ≤ 2*(k:ℤ)) (hq : |q| ≤ 2*(k:ℤ))
    (dj : (4:ℤ) ∣ j) (dq : (4:ℤ) ∣ q) :
    (∑ n ∈ Finset.range (shortCount k), phase (shortAngle k n) (-j) *
      phase (shortAngle k n) q) = if q = j then (shortCount k:ℂ) else 0 := by
  obtain ⟨u,rfl⟩ := dj
  obtain ⟨v,rfl⟩ := dq
  have ha := abs_le.mp hj
  have hb := abs_le.mp hq
  simp only [← phase_add,← Int.cast_neg,← Int.cast_add,
    show -(4*u)+4*v = 4*(-u+v) by ring]
  simp only [reduced_phase]
  rw [root_sum (short_pos k).ne' _ (by unfold shortCount; omega)]
  split_ifs <;> first | rfl | omega

end ChargeLimit.Sector
