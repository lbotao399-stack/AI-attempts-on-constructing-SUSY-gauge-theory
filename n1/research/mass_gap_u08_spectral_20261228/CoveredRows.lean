import XuGap.TupleIntegral
import XuGap.PhysicalIntegral
import XuGap.Occurrences

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Removing any off-support regularity assumption on a physical list
-/

variable (r : XuGap.ActualU1FiniteRegulator) {xs : List (SourceRow r)}

theorem continuous_length {x : SourceRow r} (c : Continuous x) :
    Continuous (fun U => rowLength (x U)) := by
  unfold rowLength rowPower
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  exact fun i _ => Complex.continuous_normSq.comp ((continuous_apply i).comp c)

theorem continuous_product (c : ∀ x ∈ xs, Continuous x) :
    Continuous (fun U => lengthProduct (materialize xs U)) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
    have h := ih (fun y hy => c y (List.mem_cons_of_mem x hy))
    exact (continuous_length r (c x List.mem_cons_self)).mul h

theorem continuous_cap (c : ∀ x ∈ xs, Continuous x) :
    ∃ L, productCap r xs L := by
  obtain ⟨L,h⟩ := isCompact_univ.bddAbove_image (continuous_product r c).continuousOn
  exact ⟨max 0 L,le_max_left _ _,fun U _ =>
    (h ⟨U,Set.mem_univ _,rfl⟩).trans (le_max_right _ _)⟩

def agreesOnSupport (xs ys : List (SourceRow r)) : Prop :=
  ∀ U, gaugeDensity r.beta U ≠ 0 → materialize xs U = materialize ys U

theorem representative_rows (c : ∀ x ∈ xs, Covered r x) :
    ∃ ys, ys.length = xs.length ∧ (∀ y ∈ ys, Continuous y) ∧ agreesOnSupport r xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,ey⟩ := c x List.mem_cons_self
    obtain ⟨ys,e,cs,es⟩ := ih (fun z hz => c z (List.mem_cons_of_mem x hz))
    refine ⟨y::ys,by simp [e],?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with h | h
      · exact h.symm ▸ hy
      · exact cs z h
    · intro U a
      rw [materialize_cons,materialize_cons,ey U a,es U a]

theorem tuple_congr {ys : List (SourceRow r)} (e : agreesOnSupport r xs ys)
    (W : Family r) {m : TupleMark r} {H : ℝ} (h : tupleCap r m H) (l : List (SourceRow r)) :
    markedTuple r W m xs l = markedTuple r W m ys l := by
  funext U
  by_cases a : gaugeDensity r.beta U = 0
  · have z : ∀ zs, markedTuple r W m zs l U = 0 := by
      intro zs
      have t := tuple_scale_bound r W m zs l U h
      rw [multi_zero r _ _ _ a,mul_zero] at t
      exact norm_eq_zero.mp (le_antisymm t (norm_nonneg _))
    rw [z,z]
  rw [markedTuple,markedTuple,e U a]

#print axioms XuGap.OriginalMeasure.Occupied.continuous_length
#print axioms XuGap.OriginalMeasure.Occupied.continuous_product
#print axioms XuGap.OriginalMeasure.Occupied.continuous_cap
#print axioms XuGap.OriginalMeasure.Occupied.representative_rows
#print axioms XuGap.OriginalMeasure.Occupied.tuple_congr

end XuGap.OriginalMeasure.Occupied
