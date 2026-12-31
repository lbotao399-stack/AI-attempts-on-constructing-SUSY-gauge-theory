import LatticeDag.Witness.Tests

/-! From pointwise bounds to one seminorm bound at a single fixed period. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap
open scoped ContDiff
open LatticeDag.ChargeWitness
variable {k : ℕ}
variable {D : Fin k → Submodule ℂ Test}

abbrev Forms (k : ℕ) := MultilinearMap ℂ (fun _ : Fin k => Test) ℂ

def CommonControl (D : Fin k → Submodule ℂ Test) (L : ℕ → Forms k) : Prop :=
  ∃ (p : Seminorm ℂ Test) (C : ℝ), Continuous p ∧
    ∀ᶠ N in atTop, ∀ f, (∀ j, f j ∈ D j) → ‖L N f‖ ≤ C * ∏ j, p (f j)

theorem sup_read (s : Finset (ℕ × ℕ)) :
    Continuous (fun f : Test => s.sup (schwartzSeminormFamily ℂ E4 ℂ) f) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : Test => (0 : ℝ))
  | insert i t _ ih =>
    simp only [Finset.sup_insert,Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).max ih

theorem fixed_control {L : ℕ → Forms k} (hD : ∀ j, IsClosed (D j : Set Test))
    (hc : ∀ N, Continuous (L N))
    (hb : ∀ f, (∀ j, f j ∈ D j) → ∃ C : ℝ, ∀ᶠ N in atTop, ‖L N f‖ ≤ C) :
    CommonControl D L := by
  letI : (uniformity Test).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI : CompleteSpace Test := XuGap.NativeSchwartz.test_complete E4
  have b := LatticeDag.ChargeWitness.baire D hD (fun _ N => L N) (fun _ => hc)
    (fun f h => Eventually.of_forall fun _ => hb f h)
  obtain ⟨_,U,hU,M,hM⟩ := b.exists
  obtain ⟨s,δ,hδ,hs⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).mp hU
  refine ⟨_,(δ⁻¹)^k * M,sup_read s,?_⟩
  filter_upwards [hM] with N hN f hf
  refine LatticeDag.ChargeWitness.scale D (L N) _ hδ ?_ f hf
  intro g hg
  exact hN g (fun j => ⟨(hg j).1,hs (by rw [Seminorm.mem_ball,sub_zero]; exact (hg j).2)⟩)

#print axioms PairedWords.Forms
#print axioms PairedWords.CommonControl
#print axioms PairedWords.sup_read
#print axioms PairedWords.fixed_control

end PairedWords
end
