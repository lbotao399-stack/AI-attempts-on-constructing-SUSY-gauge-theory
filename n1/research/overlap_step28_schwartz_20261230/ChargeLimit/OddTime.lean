import ChargeLimit.ReflectedPair
import ChargeLimit.CurrentCut

/-! The minus sign on the reflected fourth component is converted
using simultaneous inversion. A time-odd representative has value
zero at date zero, also on the support of the far test. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

def oddTime (g₄ : Current) (t : ℝ) (z : Space) := (g₄ t z - g₄ (-t) z) / 2

@[simp] lemma odd_start (g₄ : Current) (z : Space) : oddTime g₄ 0 z = 0 := by simp [oddTime]

def PositiveContinuous (j : Current) :=
  ContinuousOn (Function.uncurry j) (Ioi 0 ×ˢ univ)

lemma PositiveContinuous.slice (d : PositiveContinuous j) (ht : 0 < t) :
    Continuous (j t) := by
  exact d.comp_continuous (.prodMk_right t) fun _ => ⟨ht,mem_univ _⟩

lemma read_cont (d : PositiveContinuous j) (hc : Continuous χ) (hk : HasCompactSupport χ) :
    ContinuousOn (read χ j) (Ioi 0) := by
  refine continuousOn_integral_of_compact_support (f:=fun t z => χ z * j t z) hk.isCompact
    (((hc.comp continuous_snd).continuousOn).mul d) ?_
  exact fun _ z _ hz => by simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

structure Inversion (g₄ : Current) : Prop where
  cont : PositiveContinuous g₄
  odd : ∀ t, 0 < t → ∀ z, g₄ (-t) z = -g₄ t (-z)

namespace Inversion
variable (d : Inversion g₄)
include d

lemma rep (ht : 0 < t) (z : Space) :
    oddTime g₄ t z = (g₄ t z + g₄ t (-z))/2 := by rw [oddTime,d.odd t ht,sub_neg_eq_add]

lemma cont_neg (ht : 0 < t) : Continuous (g₄ (-t)) := by
  rw [show g₄ (-t) = fun z => -g₄ t (-z) from funext (d.odd t ht)]
  exact ((d.cont.slice ht).comp continuous_neg).neg

lemma symmetric : PositiveContinuous (oddTime g₄) := by
  let r : ℝ × Space → ℝ × Space := fun p => (p.1,-p.2)
  have hr := d.cont.comp (f:=r) (by unfold r; fun_prop)
    (fun _ h => ⟨h.1,mem_univ _⟩ : MapsTo r (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ))
  exact ((d.cont.add hr).div_const 2).congr (fun p hp => d.rep hp.1 p.2)

lemma mirror (he : ∀ z, χ (-z) = χ z) (ht : 0 < t) :
    read χ g₄ (-t) = -read χ g₄ t := by
  rw [read,read,← integral_neg,← integral_neg_eq_self (fun z => χ z * g₄ (-t) z) volume]
  simp [d.odd t ht,he]

theorem reflected (he : ∀ z, χ (-z) = χ z) (hc : Continuous χ)
    (hk : HasCompactSupport χ) (ht : 0 < t) :
    -read χ g₄ (-t) = read χ (oddTime g₄) t := by
  have h₁ := test_integrable (ζ:=χ) ⟨hc,hk⟩ (d.cont.slice ht)
  have h₂ := test_integrable (ζ:=χ) ⟨hc,hk⟩ (d.cont_neg ht)
  have hu := d.mirror he ht
  unfold read at hu ⊢
  simp only [oddTime,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub h₁ h₂]
  linarith only [hu]

end Inversion
end ChargeLimit.VacuumSign
