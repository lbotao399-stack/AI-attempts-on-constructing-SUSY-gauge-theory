import XuGap.WindowStage
import XuGap.WindowDecay

/-!
# Bounded tests, the low value and prescribed plateau budgets

The test can see the entire draw and can vary with the cutoff.
The uncut limit, when one is supplied, is retained including its sign.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.Measured.Window

attribute [local instance] Stage.space Stage.group Stage.module
variable {R : Type} [NormedField R] [NormedSpace ℝ R] {d : ℕ}

def Stage.uncut (s : Stage R d) (z : s.Ω) := (s.D z).full s.l
def Stage.trimmed (s : Stage R d) (z : s.Ω) := (s.D z).low (s.S z) s.l
def Stage.before (s : Stage R d) (v : s.Ω → R) := ∫ z, v z * s.uncut z ∂s.μ
def Stage.after (s : Stage R d) (v : s.Ω → R) := ∫ z, v z * s.trimmed z ∂s.μ

structure Stage.Test (s : Stage R d) (v : s.Ω → R) : Prop where
  full : AEStronglyMeasurable s.uncut s.μ
  weight : AEStronglyMeasurable v s.μ
  unit : ∀ᵐ z ∂s.μ, ‖v z‖ ≤ 1

theorem Stage.test_bound {s : Stage R d} (h : s.Valid) {v : s.Ω → R} (hv : s.Test v) :
    Integrable (fun z => v z * s.uncut z) s.μ ∧ Integrable (fun z => v z * s.trimmed z) s.μ ∧
    ‖s.after v - s.before v‖ ≤ s.discrepancy := by
  have full : Integrable s.uncut s.μ :=
    h.envelope.mono' hv.full (h.budgets.mono fun _ hz =>
      (hz.2.2 s.l (List.Sublist.refl _)).2)
  have u := (bounded_test _ _ full hv.weight hv.unit).1
  have t := bounded_test _ _ (Stage.cost h).1 hv.weight hv.unit
  have eq : (fun z => v z * s.trimmed z) =
      (fun z => v z * s.difference z) + (fun z => v z * s.uncut z) := by
    funext z
    change _ = v z * (s.trimmed z - s.uncut z) + v z * s.uncut z
    rw [mul_sub, sub_add_cancel]
  have f : Integrable (fun z => v z * s.trimmed z) s.μ := eq.symm ▸ t.1.add u
  refine ⟨u, f, ?_⟩
  rw [Stage.after, Stage.before, ← integral_sub f u]
  simp only [← mul_sub]
  exact t.2

variable {θ : ℝ} {s : ℕ → Stage R d}

theorem Passage.test (h : Passage θ s) (v : ∀ n, (s n).Ω → R)
    (hv : ∀ᶠ n in atTop, (s n).Test (v n)) :
    Tendsto (fun n => (s n).after (v n) - (s n).before (v n)) atTop (𝓝 0) := by
  exact squeeze_zero_norm' ((h.eventually_valid.and hv).mono fun _ hn =>
    (Stage.test_bound hn.1 hn.2).2.2) h.low

theorem Passage.transfer (h : Passage θ s) (v : ∀ n, (s n).Ω → R)
    (hv : ∀ᶠ n in atTop, (s n).Test (v n)) {c : R}
    (hc : Tendsto (fun n => (s n).before (v n)) atTop (𝓝 c)) :
    Tendsto (fun n => (s n).after (v n)) atTop (𝓝 c) := by
  simpa only [sub_add_cancel, zero_add] using (h.test v hv).add hc

omit [NormedSpace ℝ R] in
theorem plateau_passage {L A B C : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hL : 1 < L) (hA : 0 < A) (k : ℝ) (p : ℕ)
    (hu : ∀ᶠ n in atTop, (s n).Valid)
    (hm : Controlled θ (fun n => (s n).M)) (hk : Controlled θ (fun n => (s n).K))
    (he : ∀ᶠ n in atTop, |(s n).errorCost| ≤
      C * (1+(n:ℝ))^p * (sea θ L n)^(-k) * fine θ A L n)
    (hd : Tendsto (fun n => (s n).δ) atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, |(s n).envelopeCost| ≤ B) : Passage θ s :=
  ⟨hθ, hu, hm, hk, plateau_variation hθ hθ' hL hA C k p he, hd, B, hw⟩

#print axioms XuGap.Measured.Window.Stage.uncut
#print axioms XuGap.Measured.Window.Stage.trimmed
#print axioms XuGap.Measured.Window.Stage.before
#print axioms XuGap.Measured.Window.Stage.after
#print axioms XuGap.Measured.Window.Stage.Test
#print axioms XuGap.Measured.Window.Stage.test_bound
#print axioms XuGap.Measured.Window.Passage.test
#print axioms XuGap.Measured.Window.Passage.transfer
#print axioms XuGap.Measured.Window.plateau_passage

end XuGap.Measured.Window
