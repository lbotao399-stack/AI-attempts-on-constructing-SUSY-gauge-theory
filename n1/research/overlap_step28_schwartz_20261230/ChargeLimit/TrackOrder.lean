import ChargeLimit.Track
import Mathlib.Analysis.SpecificLimits.Basic

/-! Retain nested tails in the stated order. At no point must
one choose the regulator as a function of the short distance. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

namespace Track

theorem eventually {ι : Type*} [Countable ι] {l : Filter ι}
    {r : ι → (ℕ → Stage) → Prop} (h : ∀ᶠ i in l, Track (r i)) :
    Track (fun σ => ∀ᶠ i in l, r i σ) := by
  let s := {i | Track (r i)}
  have ht := Track.all (r := fun i : s => r i.val) (fun i => i.property)
  exact ht.mono (fun _ hs => h.mono fun i hi => hs ⟨i,hi⟩)

theorem upper {F : ℕ → Stage → ℝ} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ s in nested, F q s ≤ b + ε) :
    Track (fun σ => ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q in atTop, ∀ᶠ n in atTop, F q (σ n) ≤ b + ε) := by
  have ht (k : ℕ) : Track (fun σ => ∀ᶠ q in atTop, ∀ᶠ n in atTop,
      F q (σ n) ≤ b + 1 / ((k:ℝ)+1)) :=
    eventually ((h _ (by positivity : 0 < 1 / ((k:ℝ)+1))).mono fun _ => eventual)
  refine (all ht).mono ?_
  intro σ hu ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  exact (hu k).mono fun _ hq => hq.mono fun _ hn => hn.trans (by gcongr)

end Track
end ChargeLimit.Coordinates
