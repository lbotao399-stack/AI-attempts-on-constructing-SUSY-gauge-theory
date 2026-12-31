import ChargeLimit.TransportLimit

/-! In ordered-product coordinates the surviving pair in divided bare units has limit (1/2, 0). -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {ι : Type*} {l : Filter ι} {a : ι → Run}

def first (a : Run) := primary a.w/2 - secondary a.w/4
def second (a : Run) := secondary a.w/4

theorem convert (a : Run) (c : Bool) :
    Channel.combine c (primary a.w) (secondary a.w) = Cube.combo c (first a) (second a) :=
  Channel.convert c _ _

theorem ordered (h : Schedule l a) :
    Tendsto (fun i => first (a i)) l (𝓝 (1/2)) ∧
      Tendsto (fun i => second (a i)) l (𝓝 0) := by
  have ht := h.second.div_const 4
  rw [zero_div] at ht
  have hu := (h.first.div_const 2).sub ht
  rw [sub_zero] at hu
  exact ⟨hu,ht⟩

theorem regular (h : Schedule l a) : ∀ᶠ i in l, first (a i) ≠ 0 :=
  (ordered h).1.eventually (eventually_ne_nhds (by norm_num))

theorem ordered_ratio (h : Schedule l a) :
    Tendsto (fun i => second (a i) / first (a i)) l (𝓝 0) := by
  have ht := (ordered h).2.div (ordered h).1 (by norm_num)
  rwa [zero_div] at ht

theorem k₂ (h : Schedule l a) :
    Tendsto (fun i => m (a i).q) l (𝓝 (-(1/(Real.sqrt 2:ℂ)))) := by
  have ht := (h.weight.ofReal.neg).mul h.q
  simp only [mul_one,Complex.ofReal_div,Complex.ofReal_one] at ht
  exact ht

end ChargeLimit.Transport
