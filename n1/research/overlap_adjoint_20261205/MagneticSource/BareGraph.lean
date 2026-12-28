import BareContinuity

/-!
# Polynomial equations for a spanning orthonormal frame at variable rank
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

abbrev Entries (n : ℕ) := Slot n → Slot n → ℂ
abbrev GraphData (n k : ℕ) := Entries n × (Fin (2*k) → Fields n) × (Fin (2*k) → Fields n)

def onArray (M : Entries n) : Fields n →ₗ[ℂ] Fields n := onFields (Matrix.of M)

theorem continuous_array {E : Type} [TopologicalSpace E] {M : E → Entries n}
    {u : E → Fields n} (a : Continuous M) (b : Continuous u) :
    Continuous (fun z => onArray (M z) (u z)) := by
  have c : Continuous (fun z => Matrix.of (M z)) := a
  exact (flatten n).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (c.matrix_mulVec ((flatten n).toLinearMap.continuous_of_finiteDimensional.comp b))

def onFrame {d : ℕ} (v : Fin d → Fields n) (u : Fields n) :=
  ∑ i, ⟪v i,u⟫_ℂ • v i

theorem frame_mem {d : ℕ} (v : Fin d → Fields n) (u : Fields n) :
    onFrame v u ∈ span ℂ (Set.range v) :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i)))

theorem frame_fixed {d : ℕ} (v : Fin d → Fields n) (h : Orthonormal ℂ v)
    (u : Fields n) (q : u ∈ span ℂ (Set.range v)) : onFrame v u = u := by
  induction q using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    simp [onFrame,orthonormal_iff_ite.mp h,ite_smul]
  | zero => simp [onFrame]
  | add u v _ _ a b =>
    simp only [onFrame,inner_add_right,add_smul,sum_add_distrib] at *
    rw [a,b]
  | smul c t _ e =>
    simp only [onFrame,inner_smul_right,MulAction.mul_smul,←Finset.smul_sum] at *
    rw [e]

def inGraph (d : GraphData n k) : Prop :=
  (∀ i j, ⟪d.2.1 i,d.2.1 j⟫_ℂ = if i=j then 1 else 0) ∧
  (∀ i, d.2.1 (adjacent k (i,1)) = gridJ physicalJ (d.2.1 (adjacent k (i,0)))) ∧
  (∀ i, onArray d.1 (d.2.2 i) = d.2.1 i) ∧
  (∀ u, onFrame d.2.1 (onArray d.1 u) = onArray d.1 u)

theorem graph_roster (M : Entries n) (v : Fin (2*k) → Fields n) :
    (∃ w, inGraph (M,v,w)) ↔ ∃ y : Roster (LinearMap.range (onArray M)) k, v = y.v := by
  constructor
  · rintro ⟨w,h,a,q,e⟩
    refine ⟨⟨⟨v,a⟩,orthonormal_iff_ite.mpr h,?_⟩,rfl⟩
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨w i,q i⟩
    rintro _ ⟨u,rfl⟩
    exact (show onFrame v (onArray M u) = onArray M u from e u) ▸ frame_mem v (onArray M u)
  rintro ⟨y,rfl⟩
  have g (i : Fin (2*k)) : ∃ u, onArray M u = y.v i :=
    y.full.le (subset_span (Set.mem_range_self i))
  choose w h using g
  exact ⟨w,orthonormal_iff_ite.mp y.orth,y.pair,h,fun u =>
    frame_fixed y.v y.orth _ (y.full.symm.le (LinearMap.mem_range_self _ u))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_array
#print axioms XuGap.MagneticGrid.frame_mem
#print axioms XuGap.MagneticGrid.frame_fixed
#print axioms XuGap.MagneticGrid.graph_roster
