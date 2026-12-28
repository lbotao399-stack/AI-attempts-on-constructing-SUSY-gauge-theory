import XuGap.WeylCircles

/-!
# A finite family of actual odd point fields for the high-spin derivative

Only the extremal components use a scalar boost law. No simultaneous
diagonalization of the boosts for a general tensor component is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {A : ℝ → H →L[ℂ] H}

def ContinuumSector.highSpan (X : ContinuumSector S L ι) :
    Submodule ℂ (ℝ → H →L[ℂ] H) :=
  Submodule.span ℂ ((fun i e => originOp (X.fields.form i) e) ''
    {i | ∃ j, 3/2 ≤ j ∧ X.OddWeight i j})

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hc in
theorem ContinuumSector.high_points (h : A ∈ X.highSpan) :
    Nonempty (HighPoints S (X.fields.vacuum : H) A) := by
  classical
  unfold highSpan at h
  obtain ⟨t,ht,c,e⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp h
  have r (i : t) : ∃ j, 3/2 ≤ j ∧ X.OddWeight i.val j := ht i.property
  choose j hj hW using r
  choose k hK using fun i => (hW i).family hc
  let σ := (Fintype.equivFin t).symm
  refine ⟨{
    n := Fintype.card t
    j := fun i => j (σ i)
    weight := fun i => hj _
    L := fun i => k (σ i)
    c := fun i => c (σ i)
    A := fun i E => originOp (X.fields.form (σ i).val) E
    point := fun i => (hK (σ i)).some
    value := ?_
  }⟩
  intro E _ _
  have b := congrFun e E
  simp only [Finset.sum_apply,Pi.smul_apply] at b
  exact b.symm.trans (σ.sum_comp (fun i => c i • originOp (X.fields.form i.val) E)).symm

variable {D : Type} [AddCommGroup D] [Module ℂ D]
    (r : D →ₗ[ℂ] ℝ → H →L[ℂ] H)

omit [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem ContinuumSector.extremal_span {a b : ℕ} (B : SpinSlots a b →ₗ[ℂ] D)
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ z ∈ U, ∃ i j, 3/2 ≤ j ∧ X.OddWeight i j ∧
      r (B (extremal a b z)) = fun E => originOp (X.fields.form i) E)
    (v : SpinSlots a b) : r (B v) ∈ X.highSpan := by
  obtain ⟨z,hz,hc⟩ := extremal_finite a b ho hu
  obtain ⟨c,he⟩ := hc v
  rw [← he,map_sum,map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul,map_smul]
  apply Submodule.smul_mem
  obtain ⟨k,j,hj,hk,eq⟩ := h (z i) (hz i)
  exact Submodule.subset_span ⟨k,⟨j,hj,hk⟩,eq.symm⟩

#print axioms XuGap.ContinuumSector.high_points
#print axioms XuGap.ContinuumSector.extremal_span

end XuGap
