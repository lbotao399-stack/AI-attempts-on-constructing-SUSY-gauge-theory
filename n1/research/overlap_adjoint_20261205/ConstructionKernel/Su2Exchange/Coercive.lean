import Su2Exchange.Filling

/-! A nonlinear coercivity estimate in each cell, on the entire compact product and for any coarse field. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

/-- The nonnegative Wilson density with its value at the identity subtracted,
in the normalization multiplying the inverse squared bare coupling. -/
def actionAt (U : Config n) (x : Site n) (μ ν : Fin 4) :=
  if μ < ν then 2 * (2 - traceReal (plaquette U x μ ν)) else 0

def cellAction (U : Config (n*3)) (x : Site n) :=
  ∑ u : Site 3, ∑ μ, ∑ ν, actionAt U (cells n (x,u)) μ ν

theorem actionAt_eq (U : Config n) (x : Site n) {μ ν : Fin 4} (h : μ < ν) :
    actionAt U x μ ν = 2 * faceSize U x μ ν ^ 2 := by
  rw [actionAt,if_pos h,faceSize,← plaquette_group_matrix,fundamental_chord_sq]

theorem actionAt_pos (U : Config n) (x : Site n) (μ ν : Fin 4) :
    0 ≤ actionAt U x μ ν := by
  by_cases h : μ < ν
  · rw [actionAt_eq U x h]; positivity
  rw [actionAt,if_neg h]

theorem cell_pos (U : Config (n*3)) (x : Site n) : 0 ≤ cellAction U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => actionAt_pos _ _ _ _

theorem lower_face (U : Config (n*3)) (x : Site n) (u : Site 3) (μ ν : Fin 4) :
    actionAt U (cells n (x,u)) μ ν ≤ cellAction U x := by
  apply (single_le_sum (f:=fun j => actionAt U (cells n (x,u)) μ j)
    (fun _ _ => actionAt_pos _ _ _ _) (mem_univ ν)).trans
  apply (single_le_sum (f:=fun i => ∑ j, actionAt U (cells n (x,u)) i j)
    (fun _ _ => sum_nonneg fun _ _ => actionAt_pos _ _ _ _) (mem_univ μ)).trans
  exact single_le_sum (f:=fun v => ∑ i, ∑ j, actionAt U (cells n (x,v)) i j)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => actionAt_pos _ _ _ _) (mem_univ u)

theorem cell_faces (U : Config (n*3)) (x : Site n) :
    Faces U x (Real.sqrt (cellAction U x / 2)) := by
  have hq (u : Site 3) (μ ν : Fin 4) (h : μ < ν) :
      faceSize U (cells n (x,u)) μ ν ≤ Real.sqrt (cellAction U x / 2) := by
    apply Real.le_sqrt_of_sq_le
    have hs := lower_face U x u μ ν
    rw [actionAt_eq U _ h] at hs
    linarith
  intro u μ ν h _
  rcases lt_or_gt_of_ne h with h|h
  · exact hq u μ ν h
  rw [swap_face]
  exact hq u ν μ h

def cellOf (e : Remaining n) := ((cells n).symm e.val.val.1).1

def variationSq (V : Config n) (z : Remaining n → SU2) (e : Remaining n) :=
  ‖fundamental (baseFree V e) - fundamental (z e)‖^2

theorem point_action (V : Config n) (z : Remaining n → SU2) (e : Remaining n) :
    variationSq V z e ≤ 162 * cellAction (slice V z) (cellOf e) := by
  have hb := fill_free e (cell_faces (slice V z) _) (Real.sqrt_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (div_nonneg (cell_pos _ _) (by norm_num))]
  unfold cellOf
  ring

end XuGap.Su2Construction.Exchange
end

/-! Uniform local control of the surviving links by the Wilson energy on any prescribed set of cells. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def inCells (A : Finset (Site n)) := univ.filter fun e : Remaining n => cellOf e ∈ A

omit [NeZero n] in
theorem count_cell (x : Site n) (S : Finset (Remaining n)) :
    (S.filter fun e => cellOf e = x).card ≤ 324 := by
  let f : Remaining n → Link 3 := fun e => (((cells n).symm e.val.val.1).2,e.val.val.2)
  apply le_trans _ (show (univ : Finset (Link 3)).card ≤ 324 by simp [Link,Site,Fintype.card_prod])
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro i hi j hj h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have ht : cellOf i = cellOf j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact Subtype.ext (Subtype.ext (Prod.ext ((cells n).symm.injective (Prod.ext ht h1)) h2))

omit [NeZero n] in
theorem count_region (A : Finset (Site n)) : (inCells A).card ≤ 324*A.card := by
  have hs : ∀ i ∈ inCells A, cellOf i ∈ A := fun i hi => (mem_filter.mp hi).2
  have h := sum_le_sum (s:=A) (fun x _ => count_cell x (inCells A))
  have h1 := sum_fiberwise_of_maps_to hs (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h1 h
  rw [← h1,mul_comm]
  exact h

theorem weighted_fill (V : Config n) (z : Remaining n → SU2) (a : Site n → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ e, a (cellOf e) * variationSq V z e ≤
      52488 * ∑ x, a x * cellAction (slice V z) x := by
  rw [← sum_fiberwise univ cellOf,mul_sum]
  apply sum_le_sum
  intro x _
  have ht := sum_le_sum (s:=univ.filter fun e : Remaining n => cellOf e = x)
    (fun e he => mul_le_mul_of_nonneg_left (point_action V z e) (ha (cellOf e)))
  apply ht.trans
  apply le_trans (sum_congr rfl (g:=fun _ => a x * (162 * cellAction (slice V z) x))
    (fun e he => by rw [(mem_filter.mp he).2])).le
  rw [sum_const,nsmul_eq_mul]
  have hc : ((univ.filter fun e : Remaining n => cellOf e = x).card : ℝ) ≤ 324 := by
    exact_mod_cast count_cell x univ
  exact (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (ha x) (mul_nonneg (by norm_num) (cell_pos _ _)))).trans_eq (by ring)

theorem region_fill (V : Config n) (z : Remaining n → SU2) (A : Finset (Site n)) :
    ∑ e ∈ inCells A, variationSq V z e ≤ 52488 * ∑ x ∈ A, cellAction (slice V z) x := by
  have h := weighted_fill V z (fun x => if x ∈ A then 1 else 0) (by intro i; dsimp only; split <;> norm_num)
  simpa only [inCells,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using h

end XuGap.Su2Construction.Exchange
end
