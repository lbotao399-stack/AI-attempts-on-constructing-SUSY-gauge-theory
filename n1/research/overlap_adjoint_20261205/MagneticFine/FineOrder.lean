import FinePlus
import XuGap.PairFrame

/-!
# Order and span of the microscopic frames in the original particle representation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
variable {n : ℕ} {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
variable {P : Op n} {V : Ket (Slot n)} {m : ℕ}
variable {l b r : List (Fields n)} {u : Fields n}
theorem paired_flatten (a : Bare n m) :
    ∃ z : List (Test (Slot n)), pairedRows z = (List.ofFn a.v).map (flatten n) := by
  induction m with
  | zero =>
    refine ⟨[],?_⟩
    simp [pairedRows]
  | succ m ih =>
    let w : Fin (2*m) → Fields n := fun i => a.v i.succ.succ
    have pair : ∀ i, w (adjacent m (i,1)) = gridJ physicalJ (w (adjacent m (i,0))) := by
      intro i
      have t := a.pair i.succ
      have e (j : Fin 2) : adjacent (m+1) (i.succ,j) = (adjacent m (i,j)).succ.succ :=
        by rw [adjacent]; rfl
      rw [e,e] at t
      exact t
    obtain ⟨z,h⟩ := ih ⟨w,pair⟩
    refine ⟨flatten n (a.v 0)::z,?_⟩
    have t : a.v (Fin.succ 0) = gridJ physicalJ (a.v 0) := a.pair 0
    change _ = (List.ofFn (n:=2*m+2) a.v).map _
    rw [pairedRows,List.ofFn_succ,List.ofFn_succ,List.map_cons,List.map_cons,
      ←flatten_partner,←t,h]
    rfl

theorem rows_of_orth (p : Quaternionic P)
    (full : ∀ u ∈ l, u ∈ occupied P) (unit : ∀ u ∈ l, ‖u‖ = 1)
    (o : l.Pairwise (fun u v => ⟪u,v⟫_ℂ = 0)) :
    RowFrame P (l.map (flatten n)) := by
  induction l with
  | nil => exact .nil
  | cons u l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    refine .cons ?_ ?_ ?_ (ih (fun v t => full v (List.mem_cons_of_mem _ t))
      (fun v t => unit v (List.mem_cons_of_mem _ t)) b)
    · rw [inSpace,Matrix.vecMul_transpose]
      exact (occupied_mem p).mp (full u List.mem_cons_self)
    · rw [rowMetric,flatten_conjugate,inner_self_eq_norm_sq_to_K,unit _ List.mem_cons_self]
      simp
    · intro v hv
      obtain ⟨w,t,rfl⟩ := List.mem_map.mp hv
      rw [rowMetric,flatten_conjugate]
      exact inner_eq_zero_symm.mp (a w t)

theorem row_span (l : List (Fields n))
    (h : u ∈ Submodule.span ℂ {x | x ∈ l}) : flatten n u ∈ rowSpan (l.map (flatten n)) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (List.mem_map_of_mem hx)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add];exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul];exact Submodule.smul_mem _ c a

theorem roster_pair (p : Quaternionic P) (a : Roster (occupied P) m) :
    ∃ z, PairedFrame P z ∧ pairedRows z = (List.ofFn a.v).map (flatten n) := by
  obtain ⟨z,hz⟩ := paired_flatten a.toBare
  refine ⟨z,⟨?_,?_⟩,hz⟩
  · rw [hz]
    apply rows_of_orth p
    · intro u hu
      rw [←a.full]
      exact Submodule.subset_span (List.mem_ofFn.mp hu)
    · intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact a.orth.1 i
    exact List.pairwise_ofFn.mpr fun i j e => a.orth.2 e.ne
  · intro f
    rw [hz,Matrix.vecMul_transpose]
    let u := (flatten n).symm f
    have e : P *ᵥ f = flatten n (onFields P u) := by
      rw [flatten_onFields,show flatten n u = f from (flatten n).apply_symm_apply f]
    rw [e]
    apply row_span
    have t : {x | x ∈ List.ofFn a.v} = Set.range a.v := Set.ext fun _ => List.mem_ofFn
    rw [t]
    change onFields P u ∈ a.toBare.space
    rw [a.full]
    exact LinearMap.mem_range_self _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.paired_flatten
#print axioms XuGap.MagneticGrid.rows_of_orth
#print axioms XuGap.MagneticGrid.row_span
#print axioms XuGap.MagneticGrid.roster_pair
