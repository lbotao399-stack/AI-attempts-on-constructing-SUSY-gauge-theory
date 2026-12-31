import ChargeLimit.GramMean

/-! A quantitative obstruction to nontrivial mixtures. Each single
compact difference gives a certified upper bound for the mean squared
deviation of a vacuum number from a proposed value. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered

structure InvariantState (m : Word → ℂ) : Prop where
  unit : m [] = 1
  positive : Positive (entry m)
  invariant : Invariant (entry m)

lemma CoreNumbers.state {m : Word → ℂ} (h : CoreNumbers m) : InvariantState m :=
  ⟨h.unit,h.positive,h.invariant⟩

def remainder (w : Word) (z : ℂ) (d : Formal) := ket w - z • ket [] - d
def square (m : Word → ℂ) (u : Formal) := (gram (entry m) u u).re

lemma remainder_mem {w : Word} (hw : CompactWord w) (z : ℂ) {d : Formal} (hd : d ∈ compactSums) :
    remainder w z d ∈ compactSums :=
  compactSums.sub_mem (compactSums.sub_mem (compact_ket hw) (compactSums.smul_mem _
    (compact_ket (by simp [CompactWord])))) hd

lemma InvariantState.variance {m : Word → ℂ} (h : InvariantState m) (w : Word) (z : ℂ)
    {d : Formal} (hd : d ∈ differences) :
    ‖m w - z‖ ^ 2 ≤ square m (remainder w z d) := by
  obtain ⟨R⟩ := h.positive.space
  have hf : R.embed (ket []) ∈ R.movedᗮ := (R.fixed_iff h.invariant _).2
    (fun a => R.U_vacuum h.invariant a 1)
  rw [Submodule.mem_orthogonal] at hf
  have he := inner_eq_zero_symm.mp (hf _ ⟨d,hd,rfl⟩)
  have hu : ‖R.embed (ket [])‖ = 1 := R.vacuum_unit h.unit
  have hx : ⟪R.embed (ket []),R.embed (remainder w z d)⟫_ℂ = m w - z := by
    rw [remainder,map_sub,map_sub,map_smul,inner_sub_right,he,sub_zero,
      inner_sub_right,inner_smul_right,R.pairing,R.pairing,gram_ket,gram_ket,entry,
      entry,h.unit,mul_one]
  have hb := norm_inner_le_norm (𝕜:=ℂ) (R.embed (ket [])) (R.embed (remainder w z d))
  rw [hu,one_mul,hx] at hb
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    ((inner_self_eq_norm_sq (𝕜:=ℂ) _).symm.trans (congrArg Complex.re (R.pairing _ _)))

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {m : S → Word → ℂ}
    {b : Word → ℂ} {C : ℝ}

structure Dominates (P : Measure S) (m : S → Word → ℂ) (b : Word → ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  observable : ∀ w, CompactWord w → AEStronglyMeasurable (fun s => m s w) P
  finite : ∀ v ∈ compactSums, Integrable (fun s => square (m s) v) P
  upper : ∀ v ∈ compactSums, (∫ s, square (m s) v ∂P) ≤ C * square b v

theorem CompactMean.dominates (h : CompactMean P m b) : Dominates P m b 1 where
  nonneg := zero_le_one
  observable w hw := (h w hw).integrable.aestronglyMeasurable
  finite _ hv := (h.form hv hv).integrable.re
  upper _ hv := by
    rw [one_mul]
    exact ((integral_re (h.form hv hv).integrable).trans
      (congrArg Complex.re (h.form hv hv).mean)).le

theorem Dominates.variance (h : Dominates P m b C) (hs : ∀ᵐ s ∂P, InvariantState (m s))
    {w : Word} (hw : CompactWord w) (z : ℂ) {d : Formal} (hd : d ∈ compactSums ⊓ differences) :
    Integrable (fun s => ‖m s w - z‖^2) P ∧
    (∫ s, ‖m s w - z‖^2 ∂P) ≤ C * square b (remainder w z d) := by
  have hq := remainder_mem hw z hd.1
  have hi := h.finite _ hq
  have hl : ∀ᵐ s ∂P, ‖m s w - z‖^2 ≤ square (m s) (remainder w z d) :=
    hs.mono fun _ g => g.variance w z hd.2
  have hu : AEStronglyMeasurable (fun s => ‖m s w - z‖) P :=
    ((h.observable _ hw).sub aestronglyMeasurable_const).norm
  have hm : Integrable (fun s => ‖m s w - z‖^2) P := hi.mono'
    (by simp only [pow_two]; exact hu.mul hu)
    (hl.mono fun s he => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖m s w - z‖)]; exact he)
  exact ⟨hm,(integral_mono_ae hm hi hl).trans (h.upper _ hq)⟩

end ChargeLimit.GNS
