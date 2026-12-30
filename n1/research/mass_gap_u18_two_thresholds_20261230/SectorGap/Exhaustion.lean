import SectorGap.CommonCut
import SectorGap.SpectrumSets
import SectorGap.Limits
import SectorGap.Orientation

/-!
# Common thresholds on sets of arbitrarily high probability

The sequence of measurable sets exhausts almost all the sectors.
The width index is just a convenient sequence decreasing to zero.
There is no positive lower bound asserted for its limit.
-/

noncomputable section

open scoped Topology
open MeasureTheory Filter Set GoT LatticeGap

namespace SectorGap

variable {T : Theory} {D : Decomposition T} {A : Set D.Λ}

theorem exhaust (labels : LabelSpaces T) (fields : Fields T) (hd : Decomposes D)
    (meas : MeasurableSet A) (full : ∀ᵐ a ∂D.μ, a ∈ A)
    (h : ∀ a ∈ A, (D.F a).U.SpectrumIn forwardCone ∧ ∃ m, PhysicalGap (D.F a).theory m) :
    ∃ B : ℕ → Set D.Λ, Monotone B ∧ (∀ n, MeasurableSet (B n)) ∧
      Tendsto (fun n => D.μ.real (B n)) atTop (𝓝 1) ∧
      ∀ n, B n ⊆ A ∧ ∀ a ∈ B n, PhysicalGap (D.F a).theory (Profiles.width n / 2) := by
  haveI := D.prob
  let S (n : ℕ) := {a | (D.F a).U.SpectrumIn (gapped (Profiles.width n))}
  have good (n) : NullMeasurableSet (A ∩ S n) D.μ :=
    meas.nullMeasurableSet.inter (spectrum_set labels fields hd _)
  choose E sub m eq using fun n => (good n).exists_measurable_subset_ae_eq
  let B (n : ℕ) := ⋃ i ≤ n, E i
  have mono : Monotone B := by
    intro n k l
    exact iUnion₂_mono' fun i hi => ⟨i,hi.trans l,Subset.rfl⟩
  refine ⟨B,mono,fun n => .iUnion fun _ => .iUnion fun _ => m _,?_,?_⟩
  · have all : (⋃ n, B n) =ᵐ[D.μ] univ := by
      filter_upwards [full, ae_all_iff.2 eq] with a ha e
      obtain ⟨_,d,g⟩ := h a ha
      obtain ⟨n,hn⟩ := ((show Tendsto Profiles.width atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const g.positive).exists
      have k : a ∈ E n := (Iff.of_eq (e n)).2
        ⟨ha,spectrum_mono g.spectrum (Profiles.width_pos n).le hn.le⟩
      have hb : a ∈ B n := mem_iUnion₂.mpr ⟨n,le_rfl,k⟩
      exact propext ⟨fun _ => mem_univ a,fun _ => mem_iUnion.mpr ⟨n,hb⟩⟩
    have lim : Tendsto (fun n => D.μ.real (B n)) atTop (𝓝 (D.μ.real (⋃ n, B n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top D.μ _)).comp
        (tendsto_measure_iUnion_atTop (μ := D.μ) mono)
    rwa [measureReal_congr all,measureReal_univ_eq_one] at lim
  · intro n
    have inside : B n ⊆ A ∩ S n := by
      intro a ha
      obtain ⟨i,le,k⟩ := mem_iUnion₂.mp ha
      have d := sub i k
      have w : Profiles.width n ≤ Profiles.width i := by
        unfold Profiles.width
        gcongr
      exact ⟨d.1,spectrum_mono (T := (D.F a).theory) d.2 (Profiles.width_pos n).le w⟩
    refine ⟨fun _ ha => (inside ha).1,fun a ha => ?_⟩
    obtain ⟨sp,u,v⟩ := h a (inside ha).1
    exact common_cut v sp (inside ha).2 (Profiles.width_pos n)

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

/-- One number for a large measurable set, including most of each
of the two sign classes in that set. -/
def Broad (μ : Measure Λ) (T : Λ → Theory) (A : Set Λ) (z : Λ → ℂ) : Prop :=
  ∀ ε > 0, ∃ (d : ℝ) (B U W : Set Λ), 0 < d ∧ MeasurableSet B ∧ B ⊆ A ∧
    1 - ε < μ.real B ∧ (∀ a ∈ B, PhysicalGap (T a) d) ∧
    MeasurableSet U ∧ U ⊆ B ∧ 1/2 - ε < μ.real U ∧ (∀ a ∈ U, 0 < (z a).re) ∧
    MeasurableSet W ∧ W ⊆ B ∧ 1/2 - ε < μ.real W ∧ (∀ a ∈ W, (z a).re < 0)

theorem nearly_half [IsProbabilityMeasure μ] {ε : ℝ} {B S : Set Λ}
    (mb : MeasurableSet B) (big : 1 - ε < μ.real B) (p : μ.real S = 1/2) :
    1/2 - ε < μ.real (S ∩ B) := by
  have e := measureReal_diff_add_inter (μ := μ) (s := S) mb
  have h : μ.real (S \ B) ≤ μ.real Bᶜ := measureReal_mono fun _ x => x.2
  rw [measureReal_compl mb,measureReal_univ_eq_one] at h
  linarith

theorem broad (labels : LabelSpaces T) (fields : Fields T) (hd : Decomposes D)
    (meas : MeasurableSet A) (full : ∀ᵐ a ∂D.μ, a ∈ A)
    (h : ∀ a ∈ A, (D.F a).U.SpectrumIn forwardCone ∧ ∃ m, PhysicalGap (D.F a).theory m)
    {z : D.Λ → ℂ} {δ : ℝ} (o : Oriented D.μ A z δ) :
    Broad D.μ (fun a => (D.F a).theory) A z := by
  haveI := D.prob
  obtain ⟨B,_,m,l,k⟩ := exhaust labels fields hd meas full h
  obtain ⟨i,_,j,_,p,n,_,_,_,S,U,ms,mu,_,s,u,hs,hu⟩ := o
  intro ε he
  obtain ⟨r,hr⟩ := (l.eventually_const_lt (show 1 - ε < 1 by linarith)).exists
  exact ⟨_,B r,S ∩ B r,U ∩ B r,half_pos (Profiles.width_pos r),m r,(k r).1,hr,(k r).2,
    ms.inter (m r),inter_subset_right,nearly_half (m r) hr hs,fun _ a => by rw [(s a.1).2]; exact p,
    mu.inter (m r),inter_subset_right,nearly_half (m r) hr hu,fun _ a => by rw [(u a.1).2]; exact n⟩

end SectorGap

#print axioms SectorGap.exhaust
#print axioms SectorGap.nearly_half
#print axioms SectorGap.broad
