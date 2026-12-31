import ChargeLimit.MeanSpectrum

/-! Number of independent compact words modulo the closed span of
translation differences, expressed without a Hilbert space. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace ChargeLimit.GNS
open Physical

def readSum (m : Word → ℂ) : Formal →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ m

@[simp] lemma read_ket (m : Word → ℂ) (w : Word) : readSum m (ket w) = m w := by
  simp [readSum,ket]

lemma read_gram (m : Word → ℂ) (u : Formal) : readSum m u = gram (entry m) (ket []) u := by
  simp [readSum,Finsupp.linearCombination_apply,gram,ket,entry]

lemma InvariantState.bound {m : Word → ℂ} (h : InvariantState m) (u : Formal)
    {d : Formal} (hd : d ∈ differences) : ‖readSum m u‖^2 ≤ square m (u-d) := by
  obtain ⟨R⟩ := h.positive.space
  have hf : R.embed (ket []) ∈ R.movedᗮ := (R.fixed_iff h.invariant _).2
    (fun a => R.U_vacuum h.invariant a 1)
  rw [Submodule.mem_orthogonal] at hf
  have he := inner_eq_zero_symm.mp (hf _ ⟨d,hd,rfl⟩)
  have hu : ‖R.embed (ket [])‖ = 1 := R.vacuum_unit h.unit
  have hb := norm_inner_le_norm (𝕜:=ℂ) (R.embed (ket [])) (R.embed (u-d))
  have hx : ⟪R.embed (ket []),R.embed (u-d)⟫_ℂ = readSum m u := by
    rw [map_sub,inner_sub_right,he,sub_zero,R.pairing,read_gram]
  rw [hu,one_mul,hx] at hb
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    ((inner_self_eq_norm_sq (𝕜:=ℂ) _).symm.trans (congrArg Complex.re (R.pairing _ _)))

def Vanishes (b : Word → ℂ) (u : Formal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d ∈ compactSums ⊓ differences, square b (u-d) < ε

def RankAtMost (b : Word → ℂ) (k : ℕ) : Prop :=
  ∃ v : Fin k → Formal, (∀ i, v i ∈ compactSums) ∧
    ∀ w, CompactWord w → ∃ a : Fin k → ℂ, Vanishes b (ket w - ∑ i, a i • v i)

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {b : Word → ℂ} {C : ℝ}

lemma Dominates.zero_mean (h : Dominates P M b C) (hs : ∀ᵐ s ∂P, InvariantState (M s))
    {u : Formal} (hu : u ∈ compactSums) (he : Vanishes b u) :
    ∀ᵐ s ∂P, readSum (M s) u = 0 := by
  have hx (ε : ℝ) (hε : 0 < ε) : SmallMean P (fun s => readSum (M s) u) ε := by
    have hc := h.nonneg
    obtain ⟨d,hd,hq⟩ := he (ε/(C+1)) (by positivity)
    have hv := compactSums.sub_mem hu hd.1
    refine ⟨_,h.finite _ hv,(h.upper _ hv).trans ?_,hs.mono fun _ g => g.bound _ hd.2⟩
    exact (mul_le_mul_of_nonneg_left hq.le hc).trans (by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < C+1)]
      nlinarith)
  obtain ⟨φ,_,ha⟩ := small_subseq (x:=fun _ s => readSum (M s) u)
    (fun ε hε => Eventually.of_forall fun _ => hx ε hε)
  filter_upwards [ha] with s h'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds
    h'.tendsto_atTop_zero))

theorem Dominates.coordinates (h : Dominates P M b C)
    (hs : ∀ᵐ s ∂P, InvariantState (M s)) {k : ℕ}
    (hr : RankAtMost b k) (B : TestFamily) :
    ∃ (v : S → Fin k → ℂ) (a : B.Code → Fin k → ℂ), ∀ᵐ s ∂P, ∀ w : B.Code,
      M s (B.decode w) = ∑ i, a w i * v s i := by
  obtain ⟨u,hu,he⟩ := hr
  choose a ha using fun w : B.Code => he _ (B.compact w)
  refine ⟨fun s i => readSum (M s) (u i),a,ae_all_iff.mpr (fun w => ?_)⟩
  have hv : ket (B.decode w) - ∑ i, a w i • u i ∈ compactSums :=
    compactSums.sub_mem (compact_ket (B.compact w))
      (compactSums.sum_mem fun i _ => compactSums.smul_mem (a w i) (hu i))
  filter_upwards [h.zero_mean hs hv (ha w)] with s hz
  simpa only [map_sub,read_ket,map_sum,map_smul,smul_eq_mul,sub_eq_zero] using hz

end ChargeLimit.GNS
