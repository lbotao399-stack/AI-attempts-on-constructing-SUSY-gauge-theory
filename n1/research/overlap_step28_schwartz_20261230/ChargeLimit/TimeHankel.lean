import ChargeLimit.TimeStencil

/-! Positive Hankel forms at strictly positive dates. Subtracting
two translated copies of the rows preserves positivity for the
second difference. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

def Hankel (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → ∀ w : Fin n → ℝ,
    0 ≤ ∑ i, ∑ j, w i * w j * f (t i + t j)

def Tail (f : ℝ → ℝ) : Prop := ∃ M, ∀ t, 1 ≤ t → f t ≤ M

namespace Hankel
variable (p : Hankel f)
include p

lemma nonneg (ht : 0 < t) : 0 ≤ f t := by
  have he := p 1 (fun _ => t/2) (fun _ => half_pos ht) (fun _ => 1)
  simpa using he

lemma midpoint (hs : 0 < s) (ht : 0 < t) :
    2 * f ((s+t)/2) ≤ f s + f t := by
  have hp (i : Fin 2) : 0 < ![s/2,t/2] i := by
    fin_cases i <;> simp [hs,ht]
  have he := p 2 _ hp ![1,-1]
  simp [Fin.sum_univ_two,add_comm (t/2) (s/2),← add_div] at he
  linarith

theorem second (hh : 0 < h) : Hankel (Δ 2 h f) := by
  intro n t ht w
  let u := Fin.append t (fun i => t i+h)
  let v := Fin.append w (fun i => -w i)
  have hu (i : Fin (n+n)) : 0 < u i := by
    cases i using Fin.addCases with
    | left i => simpa [u] using ht i
    | right i => simpa only [u,Fin.append_right] using add_pos (ht i) hh
  have he := p (n+n) u hu v
  simp only [u,v,Fin.sum_univ_add,Fin.append_left,Fin.append_right,← Finset.sum_add_distrib] at he
  refine he.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [show 2 = Nat.succ (Nat.succ 0) from rfl,diff_succ,diff_zero,
    show t i + (t j + h) = t i + t j + h by ring,
    show t i + h + t j = t i + t j + h by ring,
    show t i + h + (t j + h) = t i + t j + h + h by ring]
  ring

lemma second_tail (b : Tail f) (hh : 0 < h) : Tail (Δ 2 h f) := by
  obtain ⟨C,hc⟩ := b
  refine ⟨2*C,fun t ht => ?_⟩
  change f t - f (t+h) - (f (t+h) - f (t+h+h)) ≤ _
  have hp := p.nonneg (t:=t+h) (by linarith)
  linarith only [hp,hc t ht,hc (t+h+h) (by linarith)]

end Hankel
end ChargeLimit.VacuumSign
