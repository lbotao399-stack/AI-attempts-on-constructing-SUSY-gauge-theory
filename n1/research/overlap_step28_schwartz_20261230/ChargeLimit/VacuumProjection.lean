import ChargeLimit.SweepLimit

/-! The exact conditional second moment is recoverable by a numerical
infimum over compact differences. The average sector need not be
ergodic, and no spectral hypothesis is used. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered

def costs (b : Word → ℂ) (v : Formal) : Set ℝ :=
  {x | ∃ d ∈ compactSums ⊓ differences, x = square b (v-d)}

def fixedSquare (b : Word → ℂ) (v : Formal) : ℝ := sInf (costs b v)

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} {b : Word → ℂ} {v : Formal}
    (h : CompactMean P (fun s => (D s).moment) b)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hv : v ∈ compactSums)
include h hs hv

lemma CompactMean.cost_bound {d : Formal} (hd : d ∈ compactSums ⊓ differences) :
    Integrable (fun s => ‖readSum (D s).moment v‖^2) P ∧
      (∫ s, ‖readSum (D s).moment v‖^2 ∂P) ≤ square b (v-d) := by
  have ht := compactSums.sub_mem hv hd.1
  have hm := h.form ht ht
  have he : (∫ s, square (D s).moment (v-d) ∂P) = square b (v-d) :=
    (integral_re hm.integrable).trans (congrArg Complex.re hm.mean)
  have hl : ∀ᵐ s ∂P, ‖readSum (D s).moment v‖^2 ≤ square (D s).moment (v-d) :=
    hs.mono fun _ g => g.numbers.state.bound _ hd.2
  have hu : AEStronglyMeasurable (fun s => ‖readSum (D s).moment v‖) P := by
    simp_rw [read_gram]
    exact (h.form (compact_ket (by simp [CompactWord])) hv).integrable.1.norm
  have hi : Integrable (fun s => ‖readSum (D s).moment v‖^2) P :=
    hm.integrable.re.mono' (by simp only [pow_two]; exact hu.mul hu)
      (hl.mono fun s g => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact g)
  exact ⟨hi,(integral_mono_ae hi hm.integrable.re hl).trans_eq he⟩

theorem CompactMean.cost_glb : IsGLB (costs b v) (∫ s, ‖readSum (D s).moment v‖^2 ∂P) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    exact (h.cost_bound hs hv hd).2
  · intro C hC
    obtain ⟨hi,ho⟩ := h.sweep_limit hs hv
    apply ge_of_tendsto ho
    refine Eventually.of_forall fun n => ge_of_tendsto (hi n) (Eventually.of_forall fun j => ?_)
    exact hC ⟨v - sweep v n j,⟨compactSums.sub_mem hv (sweep_compact hv n j),
      sweep_difference v n j⟩,by rw [sub_sub_cancel]⟩

theorem CompactMean.fixed :
    fixedSquare b v = ∫ s, ‖readSum (D s).moment v‖^2 ∂P := by
  have he : (costs b v).Nonempty := ⟨_,0,Submodule.zero_mem _,rfl⟩
  exact (h.cost_glb hs hv).csInf_eq he

theorem CompactMean.vanishes :
    Vanishes b v ↔ ∀ᵐ s ∂P, readSum (D s).moment v = 0 := by
  refine ⟨h.dominates.zero_mean (hs.mono fun _ g => g.numbers.state) hv,?_⟩
  intro hz ε hε
  have he : (∫ s, ‖readSum (D s).moment v‖^2 ∂P) = 0 :=
    integral_eq_zero_of_ae (hz.mono fun _ g => by simp [g])
  obtain ⟨x,⟨d,hd,rfl⟩,hx⟩ := (h.cost_glb hs hv).exists_between (he.trans_lt hε)
  exact ⟨d,hd,hx.2⟩

end ChargeLimit.GNS
