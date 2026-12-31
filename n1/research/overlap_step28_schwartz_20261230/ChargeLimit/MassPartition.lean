import ChargeLimit.MassContinuous

/-! A single scalar comparison ratio. At fixed volume it is continuous
and monotone, and realizes every intermediate loss. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def ratio (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (m : ℝ) :=
  partition N β c m / fermionic N β c

lemma partition_zero (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    partition N β c 0 = fermionic N β c := by
  simp only [partition,marginal_zero hc,fermionic]

lemma partition_one (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    partition N β c 1 = bosonic N β c := by
  simp only [partition,marginal_one,bosonic]

lemma ratio_zero (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : ratio N β c 0 = 1 := by
  rw [ratio,partition_zero N β hc,div_self (comparison N β hc).1.ne']

lemma ratio_one (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ratio N β c 1 = loss N β c := by
  rw [ratio,partition_one,loss]

theorem ratio_mono (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    MonotoneOn (ratio N β c) (Set.Icc 0 1) := by
  intro s hs m hm h
  exact div_le_div_of_nonneg_right (integral_mono (integrable_marginal N β hc hs)
    (integrable_marginal N β hc hm) (marginal_mono hc hs.1 h hm.2)) (comparison N β hc).1.le

theorem range_ratio (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {m : ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) : ratio N β c m ∈ Set.Icc 1 (loss N β c) :=
  ⟨(ratio_zero N β hc).symm.le.trans (ratio_mono N β hc ⟨le_rfl,zero_le_one⟩ hm hm.1),
   (ratio_mono N β hc hm ⟨zero_le_one,le_rfl⟩ hm.2).trans_eq (ratio_one N β c)⟩

theorem ratio_continuous (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ContinuousOn (ratio N β c) (Set.Icc 0 1) :=
  (partition_continuous N β hc).div_const _

theorem interpolate (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {b : ℝ}
    (h : b ∈ Set.Ioc 1 (loss N β c)) :
    ∃ m ∈ Set.Ioc (0:ℝ) 1, ratio N β c m = b := by
  have he := intermediate_value_Icc zero_le_one (ratio_continuous N β hc)
  rw [ratio_zero N β hc,ratio_one] at he
  obtain ⟨m,hm,rfl⟩ := he ⟨h.1.le,h.2⟩
  refine ⟨m,⟨hm.1.lt_of_ne ?_,hm.2⟩,rfl⟩
  intro e
  rw [← e,ratio_zero N β hc] at h
  exact (lt_irrefl _ h.1)

end ChargeLimit.MassBound
