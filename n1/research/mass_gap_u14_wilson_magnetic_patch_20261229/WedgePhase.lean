import BareKernel
import SlaterFrame

/-!
# Normed full wedges and the two ends of an ordered reading
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

variable {P : Submodule ℂ (Fields n)}

/-- No choice of ordering beyond the original roster is needed for a norm comparison. -/
theorem full_phase (a : Roster P k) (l : List (Fields n))
    (sz : l.length = 2*k) (p : ∀ u ∈ l, u ∈ P) (h : ‖filled l‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ filled l = z • a.ket := by
  obtain ⟨b,e⟩ : ∃ b : Fin (2*k) → Fields n, l = List.ofFn b := by
    rw [←sz]
    exact ⟨l.get,(List.ofFn_get l).symm⟩
  subst l
  let T := Fintype.linearCombination ℂ a.v
  have r : LinearMap.range T = P := by rw [Fintype.range_linearCombination];exact a.full
  have g (i : Fin (2*k)) : b i ∈ LinearMap.range T := by
    rw [r]
    exact p _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  choose z hz using (show ∀ i, ∃ v, T v = b i from g)
  let D : Matrix (Fin (2*k)) (Fin (2*k)) ℂ := fun i j => z j i
  have eq : filled (List.ofFn b) = D.det • a.ket := by
    have f := slater_det T D
    have u : columns T = List.ofFn a.v := by
      simp [columns,T,Fintype.linearCombination_apply_single]
    rw [u] at f
    change filled (List.ofFn fun j => T (z j)) = _ at f
    simp only [hz] at f
    exact f
  rw [eq,norm_smul,roster_norm,mul_one] at h
  exact ⟨_,h,eq⟩

variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

theorem left_metric (Z : Reading d m) (v w : Fin m → ℂ) :
    ⟪Z.L v,Z.L w⟫_ℂ = ⟪Z.R v,Z.R w⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  simp only [←map_smul,←map_add,←map_sub,Z.same]

theorem left_filled (o : Ordered Z) : ‖filled (columns Z.L)‖ = 1 := by
  apply filled_norm
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact (Z.same _).symm.trans (right_norm o i)
  · apply List.pairwise_ofFn.mpr
    intro i j h
    rw [left_metric Z,o.coordinate,Pi.single_eq_of_ne h.ne]

theorem left_in (Z : Reading d m) : ∀ u ∈ columns Z.L, u ∈ occupied d.H := by
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  rw [←Z.source]
  exact LinearMap.mem_range_self _ _

theorem straight (Z : Reading d m) (h : d.C₀ = 0) : graphColumns Z = columns Z.L := by
  rw [graphColumns,h,add_zero]
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro u hu
  rw [←onFields_projection d.H d.hH d.hh]
  exact orthogonalProjection_eq_self_iff.mpr (left_in Z u hu)

theorem source_phase (o : Ordered Z) (h : d.C₀ = 0) (y : Roster (occupied d.H) k) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ filled (graphColumns Z) = z • y.ket := by
  rw [straight Z h]
  refine full_phase y _ ?_ (left_in Z) (left_filled o)
  have a : finrank ℂ (occupied d.H) = m := by
    rw [←Z.source,LinearMap.finrank_range_of_inj Z.inj]
    simp
  rw [roster_size y] at a
  rw [columns,List.length_ofFn,a]

#print axioms XuGap.MagneticGrid.WilsonPatch.full_phase
#print axioms XuGap.MagneticGrid.WilsonPatch.left_metric
#print axioms XuGap.MagneticGrid.WilsonPatch.left_filled
#print axioms XuGap.MagneticGrid.WilsonPatch.left_in
#print axioms XuGap.MagneticGrid.WilsonPatch.straight
#print axioms XuGap.MagneticGrid.WilsonPatch.source_phase

end XuGap.MagneticGrid.WilsonPatch
