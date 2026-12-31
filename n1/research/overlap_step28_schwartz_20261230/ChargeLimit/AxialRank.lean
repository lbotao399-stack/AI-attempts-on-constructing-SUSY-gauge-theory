import ChargeLimit.AxialCoordinates

/-! Exact scalar characterizations. For rank two, a nonzero
long-distance signal of one odd product is necessary and sufficient.
There is no input Hilbert space or choice of vacuum sectors. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered

def OddSignal (m : Word → ℂ) : Prop :=
  ∃ w : Word, CompactWord w ∧ OddProduct w ∧
    ∃ z : ℂ, z ≠ 0 ∧ Tendsto (clusterValue m w w) atTop (𝓝 z)

def OddProjection (m : Word → ℂ) : Prop :=
  ∃ w : Word, CompactWord w ∧ OddProduct w ∧ ¬ Vanishes m (ket w)

def AxialRank (m : Word → ℂ) : Prop :=
  RankAtMost m 1 ∨ (RankAtMost m 2 ∧ OddSignal m)

variable {m : Word → ℂ} {k : ℕ}

theorem AxialFrame.axial_rank (hf : AxialFrame m) (hs : SpectralMoments m) (hz : AxialZeros m) :
    AxialRank m := by
  obtain ⟨A⟩ := hs.split (hf.rank_two hz hs)
  rcases A.dichotomy hf hz with ha | ha
  · exact Or.inl (A.rank_iff.mpr ha.1.le)
  obtain ⟨_,i,j,hij,_,_,⟨w,hc,ho,hn⟩,_⟩ := ha
  refine Or.inr ⟨A.rank_iff.mpr A.bound,w,hc,ho,A.M i w * A.M i w,mul_ne_zero hn hn,?_⟩
  have he := A.cluster w w
  have ht (t : Fin A.n) := A.odd_product hf hz ho ho t i
  simpa only [ht,← Finset.sum_mul,← Complex.ofReal_sum,A.total,Complex.ofReal_one,one_mul] using he

theorem OddSignal.projection (h : OddSignal m) (hs : SpectralMoments m)
    (hr : RankAtMost m k) : OddProjection m := by
  obtain ⟨A⟩ := hs.split hr
  obtain ⟨w,hc,ho,z,hz,ht⟩ := h
  refine ⟨w,hc,ho,fun hv => hz ?_⟩
  have hu (i : Fin A.n) : A.M i w = 0 := by
    simpa only [read_ket] using A.zero _ (compact_ket hc) hv i
  exact (tendsto_nhds_unique ht (A.cluster w w)).trans (by simp [hu])

theorem of_odd_projection (hs : SpectralMoments m) (hz : AxialZeros m) (hr : RankAtMost m 2)
    (h : OddProjection m) : AxialFrame m := by
  obtain ⟨A⟩ := hs.split hr
  obtain ⟨w,hc,ho,hv⟩ := h
  by_contra hn
  apply hv
  apply (A.vanishes (compact_ket hc)).mpr
  intro i
  have he : m w = A.M i w := A.constant w _ fun j =>
    of_not_not fun hd => hn (A.generates_pair A.bound hc ho hd)
  rw [read_ket,← he,hz _ ho]

theorem axial_rank_iff (hs : SpectralMoments m) (hz : AxialZeros m) :
    AxialRank m ↔ AxialFrame m := by
  refine ⟨?_,fun hf => hf.axial_rank hs hz⟩
  rintro (hr | ⟨hr,h⟩)
  · obtain ⟨A⟩ := hs.split hr
    exact A.generates_unit A.bound
  exact of_odd_projection hs hz hr (h.projection hs hr)

theorem axial_projection_iff (hs : SpectralMoments m) (hz : AxialZeros m) :
    (RankAtMost m 1 ∨ (RankAtMost m 2 ∧ OddProjection m)) ↔ AxialFrame m := by
  constructor
  · rintro (hr | ⟨hr,h⟩)
    · exact (axial_rank_iff hs hz).mp (Or.inl hr)
    exact of_odd_projection hs hz hr h
  intro hf
  rcases hf.axial_rank hs hz with hr | ⟨hr,h⟩
  · exact Or.inl hr
  exact Or.inr ⟨hr,h.projection hs hr⟩

end ChargeLimit.GNS
