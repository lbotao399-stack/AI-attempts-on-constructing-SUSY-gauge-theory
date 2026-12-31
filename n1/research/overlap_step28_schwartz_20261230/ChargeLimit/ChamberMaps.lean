import ChargeLimit.ChamberBound

/-! Testing a sequence of distributions on fixed, countably many
local probes. The uniformity requirement is itself countable. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
variable {k n : ℕ}

def bill (J : Jets) (M : ℕ) (f : localTests k n) : ℝ := M * jetSum J f.val

lemma bill_continuous (J : Jets) (M : ℕ) : Continuous (bill (k:=k) (n:=n) J M) :=
  continuous_const.mul ((jetSum_continuous J).comp continuous_subtype_val)

@[simp] lemma bill_zero (J : Jets) (M : ℕ) : bill J M (0:localTests k n) = 0 := by
  simp [bill,jetSum]

lemma approximate_local (f : localTests k n) :
    ∃ u : ℕ → ℕ, Tendsto (fun i => sampleAt k n (u i)) atTop (𝓝 f) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (sample_dense k n f)
  choose u hu using ha
  exact ⟨u,by simpa only [hu]⟩

abbrev LocalMap (k n : ℕ) := localTests k n →L[ℂ] ℂ

def SampleBound (F : ℕ → LocalMap k n) : Prop :=
  ∃ (J : Jets) (M : ℕ), ∀ i m, ‖F m (sampleAt k n i)‖ ≤ bill J M (sampleAt k n i)

variable {F : ℕ → LocalMap k n}

lemma SampleBound.extend (h : SampleBound F) :
    ∃ (J : Jets) (M : ℕ), ∀ (f : localTests k n) m, ‖F m f‖ ≤ bill J M f := by
  obtain ⟨J,M,hF⟩ := h
  exact ⟨J,M,fun f m => (sample_dense k n).induction_on f
    (isClosed_le (F m).continuous.norm (bill_continuous J M)) (fun i => hF i m)⟩

theorem sampleBound_iff : SampleBound F ↔ ∀ f, ∃ C, ∀ m, ‖F m f‖ ≤ C := by
  constructor
  · intro h f
    obtain ⟨J,M,hF⟩ := h.extend
    exact ⟨_,hF f⟩
  intro h
  have hc : Costs (fun m f => ‖F m f‖) := {
    closed := fun i _ => isClosed_le (F i).continuous.norm continuous_const
    sub := fun i f g => by rw [map_sub]; exact norm_sub_le _ _
    scale := fun i z f => by rw [map_smul,norm_smul] }
  obtain ⟨J,M,hb⟩ := hc.bound h
  exact ⟨J,M,fun i => hb _⟩

lemma SampleBound.restrict (h : SampleBound F) (u : ℕ → ℕ) : SampleBound (F ∘ u) := by
  obtain ⟨J,M,hF⟩ := h
  exact ⟨J,M,fun i m => hF i (u m)⟩

lemma SampleBound.close (h : SampleBound F) (f : localTests k n) (ε : ℝ) (he : 0 < ε) :
    ∃ i, ∀ m, dist (F m f) (F m (sampleAt k n i)) < ε := by
  obtain ⟨J,M,hF⟩ := h.extend
  obtain ⟨u,hu⟩ := approximate_local f
  have ht := (bill_continuous J M).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=f)).sub hu)
  rw [sub_self,bill_zero] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨u i,fun m => ?_⟩
  rw [dist_eq_norm,← map_sub]
  exact (hF _ m).trans_lt hi

theorem SampleBound.cauchy (h : SampleBound F)
    (hp : ∀ i, CauchySeq (fun m => F m (sampleAt k n i))) (f : localTests k n) :
    CauchySeq (fun m => F m f) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨i,hi⟩ := h.close f (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hp i) (ε/3) (by positivity)
  refine ⟨N,fun a ha b hb => ?_⟩
  apply (dist_triangle4 _ (F a (sampleAt k n i)) (F b (sampleAt k n i)) _).trans_lt
  have h' := hi b
  rw [dist_comm] at h'
  linarith [hi a,hN a ha b hb]

end ChargeLimit.Ordered
