import ChargeLimit.OneFieldRead

/-! A countable numerical predicate. Each batch and tolerance may use a different triple of Gaussian rationals. Neither upper bounds nor a lower normalization bound are imposed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

def Approx (B : TestFamily) (m : Word → ℂ) : Prop :=
  ∀ (S : Small B) (n : ℕ), ∃ q : RationalFit,
    ∀ c ∈ S.val, ‖atFit m c (rationalFit q)‖ < 1/((n:ℝ)+1)

theorem Approx.congr {m' : Word → ℂ} (he : Screen.Coincide m m') (h : Approx B m) :
    Approx B m' := by
  unfold Approx at h ⊢
  simpa only [atFit,read_congr he] using h

theorem Approx.sequence (h : Approx B m) (S : Finset (Clause B)) (hs : S.card ≤ 6) :
    ∃ X : ℕ → Fit, ∀ c ∈ S, Tendsto (fun n => atFit m c (X n)) atTop (𝓝 0) := by
  choose q hq using h ⟨S,hs⟩
  refine ⟨fun n => rationalFit (q n),fun c hc => tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hq n c hc).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem approx_of_zero (h : ∀ c : Clause B, read m z y w c = 0) : Approx B m := by
  intro S n
  let x : Fit := ![z,y,w]
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (rational_dense x)
  have he : ∀ᶠ i in atTop, ∀ c ∈ S.val, ‖atFit m c (a i)‖ < 1/((n:ℝ)+1) := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    have hl := ((continuous_read m c).tendsto x).comp ht
    rw [show atFit m c x = 0 from h c] at hl
    exact hl.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨q,hq⟩ := ha i
  exact ⟨q,by rw [hq]; exact hi⟩

theorem Algebra.approx (h : Algebra B m z y w) : Approx B m :=
  approx_of_zero (all_iff.mpr h).2

end ChargeLimit.OneField
