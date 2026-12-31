import ChargeLimit.BornTrial

/-! One signed two-point comparison along any positive scales.
Only the finitely many entries used by the indicated row are asked for.
The differentiated bump is taken *after* scaling. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}

def Matched (D : Data) (g : Test) (z y : ℂ) (r : ℕ → ℝ) (c : ℕ → ℂ) :=
  ∀ μ : Fin 4, ∀ d : Paper.Field, euclideanRows z y μ 0 d ≠ 0 →
    Tendsto (fun n => c n * reading D g (r n) μ d) atTop
      (𝓝 (pairValue 0 1 d (reflect g) (partialTest g μ)))

def UV (D : Data) (g : Test) :=
  ∃ (r : ℕ → ℝ) (c : ℕ → ℂ), Tendsto r atTop (𝓝[>] 0) ∧ Matched D g 0 1 r c

lemma Matched.limit (h : Matched D g z y r c) (hg : Free.Probe g)
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun n => c n * measurement D z y (profile g (r n))) atTop
      (𝓝 (column 0 1 z y 0 g)) := by
  have he : Tendsto (fun n => ∑ μ, ∑ d, euclideanRows z y μ 0 d *
      (c n * reading D g (r n) μ d)) atTop (𝓝 (column 0 1 z y 0 g)) := by
    refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun d _ => ?_
    by_cases hd : euclideanRows z y μ 0 d = 0
    · simp only [hd,zero_mul]
      exact tendsto_const_nhds
    exact (h μ d hd).const_mul _
  refine he.congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
  rw [measured hg D z y hn]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Matched.eventually (h : Matched D g 0 1 r c) (hg : Free.Probe g)
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, Witness D (profile g (r n)) := by
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (h.limit hg hr).eventually (eventually_ne_nhds (column_second hg).2)] with n hn he
  exact ⟨profile_order hg hn,right_ne_zero_of_mul he⟩

theorem UV.fixed (h : UV D g) (hg : Free.Probe g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧ Witness D (profile g s) := by
  obtain ⟨r,c,hr,hm⟩ := h
  obtain ⟨n,hn,hl,hq⟩ := ((hr.eventually self_mem_nhdsWithin).and
    ((hr.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).and (hm.eventually hg hr))).exists
  exact ⟨r n,hn,hl,hq⟩

end ChargeLimit.Born
