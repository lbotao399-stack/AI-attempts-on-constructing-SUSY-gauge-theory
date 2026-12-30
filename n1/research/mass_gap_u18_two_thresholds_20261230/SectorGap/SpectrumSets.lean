import LatticeDag.SectorNodes

/-!
# Detect the spectrum condition on the vacuum parameter space

Adapt the two countable tests of LatticeDag.Sectors.spectrum_descends.
We do not assume that the spectrum of the mixture has a gap. Instead
we retain the set of sectors passing each test. Its measurability up
to completion follows from a single compact-word average after the
smear-square identity.
-/

noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory Filter Set GoT LatticeGap LatticeDag.Sectors

namespace SectorGap

variable {T : Theory} {D : Decomposition T}

theorem no_smear_set (fields : Fields T) (hd : Decomposes D) (f : Test)
    {X : Combo T} (hx : X ∈ cpt T) :
    NullMeasurableSet {a | Band.smear (D.F a).U f (vec (D.F a) X) = 0} D.μ := by
  obtain ⟨g,hg⟩ := smear_square f
  have i := (average_smear fields hd.average (good_fields hd) hx g).1
  simp only [hg] at i
  have b := i.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton (0:ℂ))
  apply b.congr
  apply eventuallyEq_set.mpr
  exact Eventually.of_forall fun a => by simp [Band.smear_apply]

set_option maxHeartbeats 800000 in
theorem spectrum_set (labels : LabelSpaces T) (fields : Fields T) (hd : Decomposes D)
    (S : Set E4) : NullMeasurableSet {a | (D.F a).U.SpectrumIn S} D.μ := by
  obtain ⟨A,cA,hA,dA⟩ := countableWords T labels
  obtain ⟨B,hB,cB,dB⟩ := dense_part
    (all_separable {f : Test | Disjoint (tsupport (PoincareRep.symbol f)) S})
  have := cA.to_subtype
  have := cB.to_subtype
  have n : NullMeasurableSet
      (⋂ f : B, ⋂ X : A, {a | Band.smear (D.F a).U f.val (vec (D.F a) X.val) = 0}) D.μ :=
    .iInter fun f => .iInter fun X => no_smear_set fields hd f.val (hA X.2)
  apply n.congr
  apply eventuallyEq_set.mpr
  filter_upwards [good_fields hd] with a fa
  simp only [mem_iInter,mem_setOf_eq]
  refine ⟨fun z f hf v => ?_,fun sp f X => sp f.1 (hB f.2) _⟩
  have low (f : B) (w : (D.F a).U.smooth) : Band.smear (D.F a).U f.1 w = 0 := by
    have cl : IsClosed {v | Band.smear (D.F a).U f.1 v = 0} :=
      isClosed_eq (Band.smear (D.F a).U f.1).continuous continuous_const
    have s : (w : (D.F a).H) ∈ closure {v | Band.smear (D.F a).U f.1 v = 0} := by
      refine Metric.mem_closure_iff.mpr fun ε ε0 => ?_
      obtain ⟨X,hX,e⟩ := dA (D.F a) fa w 0 ε ε0
      rw [GoT.Point.energy_zero, Submodule.coe_sub, ← dist_eq_norm] at e
      exact ⟨_, z f ⟨X,hX⟩, e⟩
    rwa [cl.closure_eq] at s
  have one (f : B) (v : (D.F a).H) : Band.smear (D.F a).U f.1 v = 0 := by
    refine Band.eq_zero_of_smear (D.F a).U fun g => ?_
    rw [Band.smear_comm]
    exact low f ⟨_,Band.smear_mem_smooth _ g v⟩
  have cl : IsClosed {f : Test | Band.smear (D.F a).U f v = 0} :=
    isClosed_eq (smear_cont _ v) continuous_const
  exact closure_minimal (fun g hg => one ⟨g,hg⟩ v) cl (dB hf)

end SectorGap

#print axioms SectorGap.no_smear_set
#print axioms SectorGap.spectrum_set
