import ChargeLimit.SelectedPeriods
import ChargeLimit.CommonCosts

/-! One displacement and one cofinal sequence work for countably
many prescribed ultraviolet offset schedules. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}
variable {A : ℕ → ℕ → ℝ → Prop} {η K M : ℝ}

def Common (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop) (x : ℝ)
    (l : ℕ → ℕ → ℕ) : Prop :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧
  ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j, Selected B x i (l j)

namespace Deficit
variable (h : Deficit B A η K M)
include h

lemma cost_integrable (i l n : ℕ) :
    IntegrableOn ((B i l).cost η n) (Ioc a b) :=
  ((B i l).rate.integrable.abs.const_mul ((n:ℝ)+1)).add (h.integrable i l)

lemma cost_bound (i l n : ℕ) (hm : (B i l).mass ≤ 1 / ((n:ℝ)+1)) :
    (∫ x in Ioc a b, (B i l).cost η n x) ≤ 1 + M := by
  unfold Box.cost
  rw [integral_add ((B i l).rate.integrable.abs.const_mul _) (h.integrable i l),
    integral_const_mul]
  refine add_le_add ?_ (h.moment i l)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hm

theorem common (hm : Vanishes (fun i l => (B i l).mass)) (l : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Common B A x l := by
  obtain ⟨i,hi,hb⟩ := extraction_forall_of_eventually
    (fun n : ℕ => hm (1 / ((n:ℝ)+1)) (by positivity))
  let f (n j : ℕ) (x : ℝ) := (B (i n) (l j (i n))).cost η n x
  have hp (n j x) : 0 ≤ f n j x := (B _ _).cost_nonneg _ _ _
  have hf (n j) : IntegrableOn (f n j) (Ioc a b) := h.cost_integrable _ _ _
  have hc (n j) : (∫ x in Ioc a b, f n j x) ≤ 1 + M :=
    h.cost_bound _ _ n (hb n _)
  have ha : ∀ᵐ x ∂volume.restrict (Ioc a b), ∀ i k, A i k x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h.accepted i)
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc,
    common_costs (add_nonneg zero_le_one h.bound) hp hf hc] with x hx hx' ht
  obtain ⟨σ,hσ,hs⟩ := ht
  exact ⟨hx',hx,_,hi.comp hσ,fun j => selected_of_bounded h.positive i (l j) hσ (hs j)⟩

end Deficit

namespace Matching
variable {m : ℕ} {ρ lo hi : ℝ} (h : Matching B m ρ lo hi)
    (p : Deficit B A η K M) (g : Sign B A)
include h p g

theorem select (l : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Common B A x l :=
  p.common (h.mass p.bounded (p.vanishes g)) l

theorem choose (l : ℕ → ℕ → ℕ) :
    ∃ x, Common B A x l := by
  have he : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h.interval)
  haveI : NeZero (volume.restrict (Ioc a b)) :=
    ⟨fun h0 => he (by simpa using congrArg (fun μ : Measure ℝ => μ univ) h0)⟩
  exact (h.select p g l).exists

end Matching
end ChargeLimit.Selection
