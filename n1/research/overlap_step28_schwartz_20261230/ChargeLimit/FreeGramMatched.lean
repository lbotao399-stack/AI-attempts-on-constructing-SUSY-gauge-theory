import ChargeLimit.FreeGramWords
import ChargeLimit.FreeGramStability

/-! Sufficient two-stage signed comparisons. Only the scalar marked pair needs to be compared, and no joint limit in the three indices is assumed. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {r : ℕ → ℝ} {u : ℕ → ℂ}

def Trial (D : Data) (g : Test) (α : Fin 4) :=
  test (observed D g) (unitSpin α) (unitSpin α)

structure Matched (F : Flow) (D : Data) (g : Test) (α : Fin 4)
    (r : ℕ → ℝ) (u : ℕ → ℂ) : Prop where
  short : Tendsto r atTop (𝓝[>] 0)
  comparison : ∀ n, Tendsto (F.value (dilate (r n) g) α) nested
    (𝓝 (Trial D (dilate (r n) g) α))
  free : Tendsto (fun n => u n * Trial D (dilate (r n) g) α) atTop
    (𝓝 (reading g (unitSpin α)))

lemma Matched.close (h : Matched F D g α r u) :
    ∀ᶠ n in atTop, Close F (dilate (r n) g) g α (u n) := by
  filter_upwards [Metric.tendsto_nhds.mp h.free 6 (by norm_num)] with n hn
  have ht := (h.comparison n).const_mul (u n)
  filter_upwards [Metric.tendsto_nhds.mp ht 6 (by norm_num)] with x hx
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_lt_add hx hn).le.trans (by norm_num))

theorem Matched.fixed (h : Matched F D g α r u) (hg : Near g (1/24))
    (hc : Columns F δ) (hs : 0 < s) :
    ∃ t, 0 < t ∧ t < s ∧ Free.Probe (dilate t g) ∧
      TimeOrdered (packetTest (slots (dilate t g))) ∧
      Signal F (dilate t g) α ∧ Growth F (dilate t g) α δ := by
  obtain ⟨n,hn,h₁,h₂⟩ := (h.close.and ((h.short.eventually self_mem_nhdsWithin).and
    (h.short.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs))))).exists
  have ht := dilation hg.toProbe (show 0 < r n from h₁)
  exact ⟨r n,h₁,h₂,ht,ht.toBefore.ordered.ordered2,hn.signal hg,(hn.signal hg).growth hc⟩

end ChargeLimit.FreeGram
