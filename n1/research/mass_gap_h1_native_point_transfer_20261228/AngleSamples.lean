import D4Bridge.BilinearMoments

/-! Choose a basis of actual Cartesian monomials on the unit sphere. The degree for a displaced pair has one extra coordinate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical TensorProduct
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {P₀ : Separated I V} {A₀ : SiteData I V}
    {b : Bool} {v w : V} {m d : ℕ}
theorem table_degree (d : ℕ) : (cartesianTable d).order = d := by
  refine le_antisymm (cartesianTable_order d) ?_
  let j : AngleIndex d := ⟨⟨d, Nat.lt_succ_self d⟩,fun _ => 0⟩
  have h := (cartesianTable d).degree_le ((angleList d).symm j)
  change (angleList d ((angleList d).symm j)).1.val ≤ _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem angle_samples (d : ℕ) :
    ∃ S : Finset (AngleIndex d), S.card ≤ Module.finrank ℂ (cartesianSpan d) ∧
      ∀ M : Submodule ℂ AngleTest, ReadsDegree d M ↔
        ∀ a ∈ S, indexedMonomial d a ∈ M := by
  let f : AngleIndex d → cartesianSpan d :=
    fun i => ⟨indexedMonomial d i,Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ f
  haveI := cartesianSpan_finite d
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt hi.cardinalMk_le_finrank (Cardinal.nat_lt_aleph0 _))
  letI := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a,
    Finset.card_image_le.trans ((Finset.card_univ (α := κ)).le.trans hi.fintype_card_le_finrank),
    fun M => ⟨fun h i _ => h _ (Nat.le_of_lt_succ i.1.isLt) i.2,fun h => ?_⟩⟩
  have le : Submodule.span ℂ (Set.range f) ≤ M.comap (cartesianSpan d).subtype := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  intro n hn σ
  exact le (Submodule.subset_span (Set.mem_range_self (f := f)
    (⟨⟨n,Nat.lt_succ_of_le hn⟩,σ⟩ : AngleIndex d)))

def sampleAngles (d : ℕ) := (angle_samples d).choose

def sampleDegree (d : ℕ) (b : Bool) := if b then d+1 else d

theorem finite_moments_iff {L : WilsonTable (AngularHilbert d) V} :
    SiteData.moments P₀ A₀ (cartesianTable d) L b v w ↔
      ∀ i, ∀ a ∈ sampleAngles (sampleDegree d b),
        indexedMonomial (sampleDegree d b) a ∈ uniformAngle.smallTests
          (L.angularError (cartesianModes d) P₀ A₀ v w i) (SiteData.rate b) := by
  unfold SiteData.moments
  rw [table_degree]
  exact forall_congr' fun _ => (angle_samples _).choose_spec.2 _

#print axioms XuGap.NativeSchwartz.table_degree
#print axioms XuGap.NativeSchwartz.angle_samples
#print axioms XuGap.NativeSchwartz.sampleAngles
#print axioms XuGap.NativeSchwartz.sampleDegree
#print axioms XuGap.NativeSchwartz.finite_moments_iff
end XuGap.NativeSchwartz
