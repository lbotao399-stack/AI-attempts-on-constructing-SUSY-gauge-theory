import FdContactData
import EbYRate

/-!
# Recover the contact values on arbitrary word pairs from the shifted pairs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {Q : Contacts T I} {J : SpatialKernel T I} {P : tangent → I → I}
variable {G : I → I → ℂ} {C : ℝ≥0 → I → I}

theorem contact_left {u v : ℕ → ℂ} {x : ℂ}
    (d : ContactError u v) (p : Tendsto v atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  unfold ContactError at d
  simpa only [sub_add_cancel,zero_add] using d.add p

theorem contact_right {u v : ℕ → ℂ} {x : ℂ}
    (d : ContactError u v) (p : Tendsto u atTop (𝓝 x)) : Tendsto v atTop (𝓝 x) := by
  unfold ContactError at d
  simpa only [sub_sub_cancel,sub_zero] using p.sub d

theorem contact_eq {u v : ℕ → ℂ} {x y : ℂ}
    (d : ContactError u v) (p : Tendsto u atTop (𝓝 x)) (q : Tendsto v atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique p (contact_left d q)

theorem simultaneous_retreat (r : Retreat C) (j i : I) :
    ∃ n a b, C (step n) a = j ∧ C (step n) b = i := by
  obtain ⟨s,x,p,k⟩ := r.2 j
  obtain ⟨t,y,q,l⟩ := r.2 i
  obtain ⟨n,u,v⟩ := ((step_zero.eventually (gt_mem_nhds (show 0 < (s : ℝ) from p))).and
    (step_zero.eventually (gt_mem_nhds (show 0 < (t : ℝ) from q)))).exists
  refine ⟨n,C (s-step n) x,C (t-step n) y,?_,?_⟩
  · rw [r.1,add_tsub_cancel_of_le (show step n ≤ s from le_of_lt u),k]
  · rw [r.1,add_tsub_cancel_of_le (show step n ≤ t from le_of_lt v),l]

theorem contact_values (r : Retreat C) (b : ContactBound G C Q)
    (V : T.L) (g : SpaceTest) (j i : I) :
    ∃ z, Tendsto (fun n => Q n V g j i) atTop (𝓝 z) := by
  obtain ⟨n,a,d,rfl,rfl⟩ := simultaneous_retreat r j i
  obtain ⟨_,_,_,-,h⟩ := b V
  obtain ⟨_,_,_,-,-,-,e⟩ := h g n
  obtain ⟨z,p⟩ := cauchySeq_tendsto_of_complete (e a d).1
  exact ⟨z,contact_left (e a d).2 p⟩

theorem contact_coefficients (b : ContactBound G C Q) (r : ContactReads Q J) :
    GridCoefficients G C J := by
  intro V
  obtain ⟨j,N,D,d,k⟩ := b V
  refine ⟨j,N,D,d,fun g m => ?_⟩
  obtain ⟨l,a,f,v,p,c,e⟩ := k g m
  exact ⟨l,a,f,v,p,c,fun i w => contact_right (e i w).2 (r V g _ _)⟩

#print axioms FieldReconstruction.contact_left
#print axioms FieldReconstruction.contact_right
#print axioms FieldReconstruction.contact_eq
#print axioms FieldReconstruction.simultaneous_retreat
#print axioms FieldReconstruction.contact_values
#print axioms FieldReconstruction.contact_coefficients
end FieldReconstruction
