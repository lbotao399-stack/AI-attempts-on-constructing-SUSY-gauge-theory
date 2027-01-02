import MeasurableMaximum.Realize

/-! For positive degree the ordered word can be made nonnegative without altering any row norm or projected support. -/
namespace XuGap.MeasurableMaximum
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
variable [NeZero n] (β : ℝ) (U : Config n)
    (g : gaugeDensity β U ≠ 0) (lo : 2 ≤ n) (even : Even n)
    (hk : Even k)
local notation "D" => overlap U
local notation "G" => gaugeDensity β U
local notation "W" => fieldWord U masslessTuning k

def phase (w : ℂ) : ℂ := if w = 0 then 1 else (‖w‖:ℂ)/w

theorem unit (w : ℂ) : ‖phase w‖ = 1 := by
  by_cases h : w = 0
  · simp [phase,h]
  rw [phase,if_neg h,norm_div,Complex.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem adjust (w : ℂ) : phase w * w = (‖w‖:ℂ) := by
  by_cases h : w = 0
  · simp [h]
  rw [phase,if_neg h,div_mul_cancel₀ _ h]

theorem scale (F : Fin k → Slot n → ℂ) (c : Fin k → ℂ) :
    W (fun i => c i • F i) = (∏ i, c i) * W F :=
  PairedCells.scale (orderedMatrix (majoranaMatrix U masslessTuning))
    (fun i j => F i ((slotOrder n).symm j)) c

theorem positive (h : 0 < k) (F : Fin k → Slot n → ℂ)
    (p : ∀ i, length (F i) ≤ 1) (P : Fin k → Op n) (t : ∀ i, F i ᵥ* P i = F i) :
    ∃ R : Fin k → Slot n → ℂ, (∀ i, length (R i) ≤ 1) ∧
      (∀ i, R i ᵥ* P i = R i) ∧ W R = (‖W F‖:ℂ) := by
  let j : Fin k := ⟨0,h⟩
  let c (i : Fin k) := if i = j then phase (W F) else 1
  have a : ∏ i, c i = phase (W F) := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ e => if_neg e)]
    exact if_pos rfl
  refine ⟨fun i => c i • F i,fun i => ?_,fun i => ?_,?_⟩
  · have b : ‖c i‖ = 1 := by unfold c; split; apply unit; apply norm_one
    change length (fun l => c i * F i l) ≤ 1
    rw [OrderedBound.scalar,b,one_mul]
    exact p i
  · rw [smul_vecMul,t]
  rw [scale,a,adjust]

theorem empty (h : 0 < k) :
    W (fun _ => 0) = 0 := by
  have t := scale U (fun _ : Fin k => 0) (fun _ => 0)
  simpa [zero_pow h.ne'] using t

omit [NeZero n] in
theorem length_zero : length (0 : Slot n → ℂ) = 0 := by
  simp [OrderedBound.length]

end

/-! The Borel maximizer attains the real gauge-weighted leading product, including the empty and overfull words. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
variable [NeZero n] (β : ℝ) (U : Config n)
    (g : gaugeDensity β U ≠ 0) (lo : 2 ≤ n) (even : Even n)
    (hk : Even k)
local notation "D" => overlap U
local notation "G" => gaugeDensity β U
local notation "W" => fieldWord U masslessTuning k

open ActualU2GaugeMass

theorem excess (h : slotCount n < k) : ModeProduct.leading D k = 0 := by
  have t : Fintype.card (Slot n) = slotCount n :=
    (Fintype.card_congr (slotOrder n)).trans (Fintype.card_fin _)
  exact ModeProduct.overfull _ _ (t.trans_lt h)
    (fun i => ModeProduct.unit (ModeProduct.interval D (ModeProduct.dirac U) i))

theorem upper (F : Fin k → Slot n → ℂ) (p : ∀ i, length (F i) ≤ 1) :
    ‖(G : ℂ) * W F‖ ≤ ModeProduct.density β U k := by
  rw [norm_mul,Complex.norm_of_nonneg (gauge_density_nonnegative β U),ModeProduct.density]
  by_cases h : G = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (MaximumWord.bound β U h F p)
    (gauge_density_nonnegative β U)

include lo even hk

theorem point :
    ∃ F : Fin k → Slot n → ℂ, (∀ i, length (F i) ≤ 1) ∧
      (G : ℂ) * W F = (ModeProduct.density β U k : ℂ) := by
  rw [ModeProduct.density,Complex.ofReal_mul]
  by_cases t : G = 0
  · exact ⟨fun _ => 0,fun _ => (length_zero.trans_le zero_le_one),by simp [t]⟩
  by_cases y : k = 0
  · subst k
    refine ⟨fun i => i.elim0,fun i => i.elim0,?_⟩
    rw [fieldWord_empty,ModeProduct.vacuum_zero β U t lo even]
    exact congrArg _ (MassPair.real β U t masslessTuning)
  by_cases m : k ≤ N
  · obtain ⟨F,b,_,e⟩ := MaximumWord.maximum β U t hk m
    obtain ⟨R,c,_,d⟩ := positive U (Nat.pos_of_ne_zero y) F (fun i => (b i).le)
      (fun _ => 1) (fun _ => vecMul_one _)
    exact ⟨R,c,by rw [d,e]⟩
  exact ⟨fun _ => 0,fun _ => length_zero.trans_le zero_le_one,
    by rw [empty U (Nat.pos_of_ne_zero y),excess U (lt_of_not_ge m),Complex.ofReal_zero]⟩

theorem full :
    ∃ F : Config n → Fin k → Slot n → ℂ,
      (∀ i, BareBound.BoundedRow (fun A => F A i)) ∧
      ∀ A, (∀ i, length (F A i) ≤ 1) ∧ (gaugeDensity β A : ℂ) *
        fieldWord A masslessTuning k (F A) = (ModeProduct.density β A k : ℂ) := by
  obtain ⟨F,b,t⟩ := realize β (fun _ _ => 1 : Config n → Fin k → Op n)
    (fun _ _ _ => measurable_const) (fun A => (ModeProduct.density β A k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (ModeProduct.borel β k)) (by
      intro A
      obtain ⟨R,c,h⟩ := point β A lo even hk
      exact ⟨R,c,fun _ => vecMul_one _,h⟩)
  exact ⟨F,b,fun A => ⟨(t A).1,(t A).2.2⟩⟩

end

end
end XuGap.MeasurableMaximum
#print axioms XuGap.MeasurableMaximum.phase
#print axioms XuGap.MeasurableMaximum.unit
#print axioms XuGap.MeasurableMaximum.adjust
#print axioms XuGap.MeasurableMaximum.scale
#print axioms XuGap.MeasurableMaximum.positive
#print axioms XuGap.MeasurableMaximum.empty
#print axioms XuGap.MeasurableMaximum.length_zero
#print axioms XuGap.MeasurableMaximum.excess
#print axioms XuGap.MeasurableMaximum.upper
#print axioms XuGap.MeasurableMaximum.point
#print axioms XuGap.MeasurableMaximum.full
