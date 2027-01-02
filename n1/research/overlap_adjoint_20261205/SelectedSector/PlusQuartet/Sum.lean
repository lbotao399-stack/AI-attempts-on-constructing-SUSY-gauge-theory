import PlusQuartet.Count

/-! A positive-chirality pair can survive only at index plus four, with precisely four complex zero modes. The signed index is the original plus-minus difference. -/
namespace XuGap.PlusQuartet
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
open OriginalMeasure (plusModes minusModes indexValue count_chiral)
open Module (finrank)
variable (r : ActualU1FiniteRegulator) (A : r.gaugeConfig)
    (a : gaugeDensity r.beta A ≠ 0)
local notation "H" => KernelOrder.density r.beta A 2
local notation "y" => ∑ i, ChiralQuartet.diagonal A i
local notation "ι" => indexValue r A

omit [NeZero n]

include a

theorem classify (b : nullity A = 4) :
    (ι = -4 ∧ y = 0) ∨ (ι = 0 ∧ y = 1) ∨ (ι = 4 ∧ y = 2) := by
  have h := count r A a
  have v := count_chiral r A a
  rw [← AdjointIndex.multiplicity r A,b] at v
  obtain ⟨k,hk⟩ := OriginalMeasure.plus_even r A a
  have cases : finrank ℂ (plusModes r A) = 0 ∨ finrank ℂ (plusModes r A) = 2 ∨
      finrank ℂ (plusModes r A) = 4 := by omega
  rw [OriginalMeasure.indexValue]
  rcases cases with e|e|e
  · left
    refine ⟨by omega,?_⟩
    rw [e,Nat.cast_zero] at h
    linarith
  · right; left
    refine ⟨by omega,?_⟩
    rw [e] at h
    norm_num at h
    linarith
  · right; right
    refine ⟨by omega,?_⟩
    rw [e] at h
    norm_num at h
    linarith

theorem normalized (b : nullity A = 4) :
    (∑ i, ∑ j, minor A i j) = if ι = 4 then 2 else 0 := by
  rw [total r.beta A a]
  rcases classify r A a b with ⟨h,v⟩|⟨h,v⟩|⟨h,v⟩ <;> rw [h,v] <;> norm_num

theorem zero (b : nullity A = 4) (c : ι ≠ 4)
    (i j : Site r.geometry.n × Fin 3) : minor A i j = 0 := by
  have e := normalized r A a b
  rw [if_neg c] at e
  have l := ChiralQuartet.nonnegative r.beta A a
  refine le_antisymm ?_ (l i j)
  calc
    minor A i j ≤ ∑ t, minor A i t :=
      Finset.single_le_sum (fun t _ => l i t) (Finset.mem_univ j)
    _ ≤ ∑ v, ∑ t, minor A v t :=
      Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun t _ => l v t)) (Finset.mem_univ i)
    _ = 0 := e

theorem positive (b : nullity A = 4) (c : ι = 4) :
    0 < H ∧ ∃ i j, i ≠ j ∧ 0 < minor A i j := by
  have h := normalized r A a b
  rw [if_pos c] at h
  constructor
  · rw [KernelOrder.equal r.beta A 2 b,MassPolynomial.density]
    have t := KernelOrder.twice r.beta A a r.geometry.lower r.geometry.even
    rw [show 2 = KernelOrder.orderAtZero A by omega]
    exact mul_pos (lt_of_le_of_ne (ActualU2GaugeMass.gauge_density_nonnegative _ _) (Ne.symm a))
      (KernelOrder.positive _ _ a r.geometry.lower r.geometry.even)
  by_contra! g
  have v : (∑ i, ∑ j, minor A i j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases s : i = j
    · exact s ▸ (ChiralQuartet.self r.beta A a j).le
    exact g i j s
  linarith

end

/-! Decompose the entire centered, off-diagonal positive-pair weight according to the actual bare index. Configurations outside the plus-four layer contribute zero. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
open OriginalMeasure (plusModes minusModes indexValue count_chiral)
open Module (finrank)
variable (r : ActualU1FiniteRegulator) (A : r.gaugeConfig)
    (a : gaugeDensity r.beta A ≠ 0)
local notation "H" => KernelOrder.density r.beta A 2
local notation "y" => ∑ i, ChiralQuartet.diagonal A i
local notation "ι" => indexValue r A

omit [NeZero n]

def weight := if ι = 4 then H else 0

def joint (i j : Site r.geometry.n × Fin 3) := H * minor A i j

theorem active :
    0 < weight r A ↔ 0 < gaugeDensity r.beta A ∧ nullity A = 4 ∧ ι = 4 := by
  by_cases u : gaugeDensity r.beta A = 0
  · have e : H = 0 := by simp [KernelOrder.density,MassPolynomial.density,u]
    simp [weight,e,u]
  by_cases v : nullity A = 4
  · by_cases c : ι = 4
    · have y0 := lt_of_le_of_ne (ActualU2GaugeMass.gauge_density_nonnegative _ _) (Ne.symm u)
      simp [weight,v,c,y0,(positive r A u v c).1]
    simp [weight,c]
  simp [weight,v,KernelOrder.outside r.beta A 2 v]

theorem nonnegative : 0 ≤ weight r A := by
  unfold weight
  split
  · exact KernelOrder.nonnegative _ _ r.geometry.lower r.geometry.even 2
  exact le_rfl

variable (l t : Site r.geometry.n × Fin 3)

theorem restrict : joint r A l t = weight r A * minor A l t := by
  unfold weight joint
  by_cases u : gaugeDensity r.beta A = 0
  · have e : H = 0 := by simp [KernelOrder.density,MassPolynomial.density,u]
    simp [e]
  by_cases v : nullity A = 4
  · split
    · rfl
    rw [zero r A u v ‹_›,mul_zero,mul_zero]
  simp [KernelOrder.outside r.beta A 2 v]

theorem law (neq : l ≠ t) :
    (gaugeDensity r.beta A:ℂ) * ChiralQuartet.observed A l t = (joint r A l t:ℂ) :=
  ChiralQuartet.distinct _ _ r.geometry.lower r.geometry.even r.beta_nonneg _ _ neq

theorem diagonal_zero : joint r A l l = 0 := by
  rw [restrict]
  rcases (nonnegative r A).eq_or_lt with u|u
  · rw [← u,zero_mul]
  rw [ChiralQuartet.self r.beta A ((active r A).mp u).1.ne',mul_zero]

theorem upper : 0 ≤ joint r A l t ∧ joint r A l t ≤
    weight r A * (ChiralQuartet.diagonal A l * ChiralQuartet.diagonal A t) := by
  rw [restrict]
  rcases (nonnegative r A).eq_or_lt with u|u
  · simp [← u]
  exact ⟨mul_nonneg u.le (ChiralQuartet.nonnegative r.beta A ((active r A).mp u).1.ne' _ _),
    mul_le_mul_of_nonneg_left (ChiralQuartet.minor_le A l t) u.le⟩

theorem row_total :
    (∑ j, joint r A l j) = weight r A * ChiralQuartet.diagonal A l := by
  simp_rw [restrict r A]
  rw [← Finset.mul_sum]
  rcases (nonnegative r A).eq_or_lt with u|u
  · simp [← u]
  obtain ⟨g,h,v⟩ := (active r A).mp u
  have two : y = 2 := by
    rcases classify r A g.ne' h with ⟨c,e⟩|⟨c,e⟩|⟨c,e⟩ <;> first | exact e | omega
  rw [marginal r.beta A g.ne',two]
  ring

theorem mass :
    (∑ i, ∑ j, joint r A i j) = 2 * weight r A := by
  simp_rw [restrict r A,← Finset.mul_sum]
  rcases (nonnegative r A).eq_or_lt with u|u
  · simp [← u]
  obtain ⟨g,h,v⟩ := (active r A).mp u
  rw [normalized r A g.ne' h,if_pos v,mul_comm]

theorem detects :
    (∃ i j, i ≠ j ∧ 0 < ((gaugeDensity r.beta A:ℂ) * ChiralQuartet.observed A i j).re) ↔
      0 < gaugeDensity r.beta A ∧ nullity A = 4 ∧ ι = 4 := by
  constructor
  · rintro ⟨i,j,e,aij⟩
    rw [law r A i j e,Complex.ofReal_re,restrict] at aij
    apply (active r A).mp
    exact (nonnegative r A).lt_of_ne (by intro h; rw [← h,zero_mul] at aij; exact lt_irrefl _ aij)
  rintro ⟨g,v,c⟩
  obtain ⟨h,i,j,e,f⟩ := positive r A g.ne' v c
  exact ⟨i,j,e,by rw [law r A i j e,Complex.ofReal_re,joint]; exact mul_pos h f⟩

end

/-! Summing over all distinct ordered pairs detects the whole index-plus-four layer with coefficient two. The observable sum is stated before any division. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
open OriginalMeasure (plusModes minusModes indexValue count_chiral)
open Module (finrank)
variable (r : ActualU1FiniteRegulator) (A : r.gaugeConfig)
    (a : gaugeDensity r.beta A ≠ 0)
local notation "H" => KernelOrder.density r.beta A 2
local notation "y" => ∑ i, ChiralQuartet.diagonal A i
local notation "ι" => indexValue r A

omit [NeZero n]
open ChiralQuartet (observed)

theorem off_diagonal :
    (∑ i, ∑ j, if i = j then (0:ℂ) else (gaugeDensity r.beta A:ℂ) * observed A i j) =
      ((2 * weight r A:ℝ):ℂ) := by
  rw [← mass r A,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  · subst t
    rw [diagonal_zero,Complex.ofReal_zero]
  exact law r A l t ‹_›

theorem positive_row (b : 0 < weight r A) : y = 2 := by
  obtain ⟨g,v,c⟩ := (active r A).mp b
  rcases classify r A g.ne' v with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;> first | exact e | omega

theorem traces :
    (∑ i, ∑ j, weight r A * (ChiralQuartet.diagonal A i * ChiralQuartet.diagonal A j)) =
      4 * weight r A := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rcases (nonnegative r A).eq_or_lt with h|h
  · simp [← h]
  rw [positive_row r A h]
  ring

theorem symmetry (l t : Site r.geometry.n × Fin 3) :
    joint r A l t = joint r A t l := by
  rw [restrict,restrict]
  rcases (nonnegative r A).eq_or_lt with h|h
  · simp [← h]
  rw [ChiralQuartet.symm r.beta A ((active r A).mp h).1.ne']

end

end
end XuGap.PlusQuartet
#print axioms XuGap.PlusQuartet.classify
#print axioms XuGap.PlusQuartet.normalized
#print axioms XuGap.PlusQuartet.zero
#print axioms XuGap.PlusQuartet.positive
#print axioms XuGap.PlusQuartet.weight
#print axioms XuGap.PlusQuartet.joint
#print axioms XuGap.PlusQuartet.active
#print axioms XuGap.PlusQuartet.nonnegative
#print axioms XuGap.PlusQuartet.restrict
#print axioms XuGap.PlusQuartet.law
#print axioms XuGap.PlusQuartet.diagonal_zero
#print axioms XuGap.PlusQuartet.upper
#print axioms XuGap.PlusQuartet.row_total
#print axioms XuGap.PlusQuartet.mass
#print axioms XuGap.PlusQuartet.detects
#print axioms XuGap.PlusQuartet.off_diagonal
#print axioms XuGap.PlusQuartet.positive_row
#print axioms XuGap.PlusQuartet.traces
#print axioms XuGap.PlusQuartet.symmetry
