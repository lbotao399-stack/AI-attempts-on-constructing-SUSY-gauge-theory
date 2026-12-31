import ChargeLimit.MixingDet
import ChargeLimit.MixingCriterion

/-! Each pair of tests may choose its own arbitrarily late cutoffs, and a fresh coefficient ratio on each chosen cutoff. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

variable {S T : Table B}

def PairTest (S T : Table B) :=
  ∀ p q : Slot B, ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
    ∃ r : ℂ, ‖relative r (S p n) (T p n)‖ < δ ∧ ‖relative r (S q n) (T q n)‖ < δ

theorem Passes.pair (h : Passes S T r) : PairTest S T := by
  intro p q δ hδ
  have he (p : Slot B) := (h p).norm
  simp only [norm_zero] at he
  apply Eventually.frequently
  filter_upwards [(he p).eventually (gt_mem_nhds hδ),(he q).eventually (gt_mem_nhds hδ)]
    with n hp hq
  exact ⟨r n,hp,hq⟩

theorem Columns.rank (h : Columns D S T) (hc : PairTest S T) : RankAtMostOne B D := by
  intro p q
  let A := ‖p.read D 1 0‖ + ‖p.read D 0 1‖ + (‖q.read D 1 0‖ + ‖q.read D 0 1‖)
  have ht := (((h.first p).mul (h.second q)).sub ((h.first q).mul (h.second p))).norm
  have he := ((h.first p).norm.add (h.second p).norm).add
    ((h.first q).norm.add (h.second q).norm)
  have hu (δ : ℝ) (hd : 0 < δ) :
      ‖p.read D 1 0 * q.read D 0 1 - q.read D 1 0 * p.read D 0 1‖ ≤ δ*A := by
    apply le_of_tendsto_of_tendsto_of_frequently ht (he.const_mul δ)
    apply (hc p q δ hd).mono
    rintro n ⟨r,hp,hq⟩
    exact det_small r _ _ _ _ hp hq
  have hz := (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const A
  rw [zero_mul] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hz
    (eventually_mem_nhdsWithin.mono fun δ hδ => hu δ hδ)))

theorem Columns.local_iff (h : Columns D S T) : PairTest S T ↔ Minors S T :=
  ⟨fun hc => h.minors.mpr (h.rank hc),fun hm =>
    let ⟨_,hr⟩ := h.projective.mp hm
    hr.pair⟩

end ChargeLimit.Mixing
