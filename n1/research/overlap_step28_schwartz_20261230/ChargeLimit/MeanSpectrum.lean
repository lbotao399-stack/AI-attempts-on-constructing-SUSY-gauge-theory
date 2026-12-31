import ChargeLimit.SpectralCode

/-! The spectrum condition passes to almost every component. Only a
one-sided bound on the mean of compact quadratic forms is needed. No
spectral measure or operator has to vary measurably with the sector. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered Realization

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
    {m : S → Word → ℂ} {b : Word → ℂ} {C : ℝ} {D : S → Data}

lemma Dominates.subsequence (h : Dominates P m b C)
    (hp : ∀ᵐ s ∂P, Positive (entry (m s))) {v : ℕ → Formal} (hv : ∀ n, v n ∈ compactSums)
    (hz : Tendsto (fun n => square b (v n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ s ∂P, Tendsto (fun n => square (m s) (v (φ n))) atTop (𝓝 0) := by
  let x (n : ℕ) (s : S) : ℂ := (Real.sqrt (square (m s) (v n)):ℂ)
  have he (s : S) (hs : Positive (entry (m s))) (n : ℕ) :
      ‖x n s‖^2 = square (m s) (v n) := by
    unfold x
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Real.sq_sqrt (hs.nonnegative (v n))
  have ht := hz.const_mul C
  rw [mul_zero] at ht
  have hx (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, SmallMean P (x n) ε := by
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    exact ⟨fun s => square (m s) (v n),h.finite _ (hv n),(h.upper _ (hv n)).trans hn.le,
      hp.mono fun s hs => (he s hs n).le⟩
  obtain ⟨φ,hφ,ha⟩ := small_subseq hx
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hp,ha] with s hs hu
  exact hu.tendsto_atTop_zero.congr' (Eventually.of_forall fun n => he s hs _)

theorem Dominates.zero_test (h : Dominates P (fun s => (D s).moment) b C)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) {f : Test} {w : Word} (hw : CompactWord w)
    (hz : zeroTest b f w) : ∀ᵐ s ∂P, zeroTest (D s).moment f w := by
  obtain ⟨φ,hφ,ha⟩ := h.subsequence (hs.mono fun _ g => g.numbers.positive)
    (compact_quadrature f (compact_ket hw)) hz
  filter_upwards [hs,ha] with s ht hu
  have hv := square_tend ht.baseModel f (ket w)
  rw [ht.number] at hv
  have he := tendsto_nhds_unique (hv.comp hφ.tendsto_atTop) hu
  rw [he] at hv
  exact hv

theorem Dominates.spectrum (h : Dominates P (fun s => (D s).moment) b C)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hb : spectralTable b) :
    ∀ᵐ s ∂P, WightmanData (D s) := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨F,hF,hc,hd⟩ := dense_outside B
  haveI := hF.to_subtype
  have he : ∀ᵐ s ∂P, ∀ f : F, ∀ w : B.Code,
      zeroTest (D s).moment f.val (B.decode w) :=
    ae_all_iff.mpr fun f => ae_all_iff.mpr fun w =>
      h.zero_test hs (B.compact w) (hb f.val (hc f.property) _ (B.compact w))
  filter_upwards [hs,he] with s g hz
  have ha : SpectrumCondition g.model := by
    apply spectrum_codes g.baseModel B hd
    intro f hf w
    rw [g.number]
    exact hz ⟨f,hf⟩ w
  have hr := Realization.energy g.baseModel ha
  rw [g.number] at hr
  exact ⟨g,hr⟩

theorem CompactMean.spectrum (h : CompactMean P (fun s => (D s).moment) b)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hb : spectralTable b) :
    ∀ᵐ s ∂P, WightmanData (D s) := h.dominates.spectrum hs hb

end ChargeLimit.GNS
