import ChargeLimit.FiniteRows

/-! A common Ward triple and a comparison across rotated charts can
both be tested without any reconstructed moment or limit table. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS Rotation Reflection
variable {P : ∀ k, Patch k} {L : Regulators} {B : TestFamily} {z y w : ℂ}

def clockError (z y : ℂ) (m : Word → ℂ) : ℝ := |Ward.vacuumTest m z y|

def wardError (B : TestFamily) (z y w : ℂ) (i : B.Insertion) (b : B.Code) (m : Word → ℂ) :=
  |Ward.error B m z y w i b|

lemma clock_continuous (z y : ℂ) : Continuous (clockError z y) := by
  unfold clockError Ward.vacuumTest
  simp only [read_gram]
  exact (Complex.continuous_re.comp (gram_continuous _ _)).abs

lemma ward_continuous (B : TestFamily) (z y w : ℂ) (i : B.Insertion) (b : B.Code) :
    Continuous (wardError B z y w i b) := (square_continuous _).abs

structure RawWard (B : TestFamily) (P : ∀ k, Patch k) (L : Regulators) (z y w : ℂ) : Prop where
  nonzero : w ≠ 0
  vacuum : ∀ r, Ceiling L (evaluate P (clockError z y)) (node r)
  equations : ∀ i b r, Ceiling L (evaluate P (wardError B z y w i b)) (node r)

theorem raw_ward_iff (h : Sampled P L) :
    RawWard B P L z y w ↔ Ward.Counted B (decoded P L) z y w := by
  have hv := (h.readout (clock_continuous z y)).zero_iff (abs_nonneg _)
  have he (i b) := (h.readout (ward_continuous B z y w i b)).zero_iff (abs_nonneg _)
  simp only [clockError,wardError,abs_eq_zero] at hv he
  exact ⟨fun ht => ⟨ht.nonzero,hv.mp ht.vacuum,fun i b => (he i b).mp (ht.equations i b)⟩,
    fun ht => ⟨ht.nonzero,hv.mpr ht.vacuum,fun i b => (he i b).mpr (ht.equations i b)⟩⟩

lemma RawWard.along (h : RawWard B P L z y w) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    RawWard B P (L.along σ) z y w :=
  ⟨h.nonzero,fun r => (h.vacuum r).along hσ,fun i b r => (h.equations i b r).along hσ⟩

variable {k : ℕ}

def chartError (v w : Reading k) (D : Data) (t : ℕ) := ‖averaged D v t - averaged D w t‖

lemma chart_readout (h : Sampled P L) (v w : Reading k) :
    Readout L (chartError v w) ‖value L.table v - value L.table w‖ := by
  obtain ⟨hc,hd⟩ := sampled_regular h
  refine ⟨?_,((averaged_limit hd v).sub (averaged_limit hd w)).norm⟩
  filter_upwards [averaged_raw hc v,averaged_raw hc w] with t hv hw
  exact (hv.sub hw).norm

def RawCharts (L : Regulators) : Prop :=
  ∀ k, ∃ n, ∀ p ∈ probes (panel k n), ∀ r, Ceiling L (chartError p.val.1 p.val.2) (node r)

theorem raw_charts_iff (h : Sampled P L) : RawCharts L ↔ ChartTests L := by
  obtain ⟨hc,hd⟩ := sampled_regular h
  refine forall_congr' fun k => exists_congr fun n => forall_congr' fun p =>
    forall_congr' fun _ => ?_
  rw [(chart_readout h p.val.1 p.val.2).zero_iff (norm_nonneg _),
    norm_eq_zero,sub_eq_zero,matches_iff hc hd]

lemma RawCharts.along (h : RawCharts L) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    RawCharts (L.along σ) := by
  intro k
  obtain ⟨n,hc⟩ := h k
  exact ⟨n,fun p hp r => (hc p hp r).along hσ⟩

lemma _root_.ChargeLimit.Reflection.CountedReflection.along (h : CountedReflection L)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : CountedReflection (L.along σ) :=
  fun F hF δ hδ => hσ.eventually (h F hF δ hδ)

end ChargeLimit.Reconstruction
