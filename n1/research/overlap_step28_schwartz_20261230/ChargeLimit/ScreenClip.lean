import ChargeLimit.ScreenOrders

/-! Zero out every unused order, without any positivity assumption on the resulting truncated list. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

open Classical in
def clip (m : Word → ℂ) (b : Word) := if allows b.length then m b else 0

def Coincide (m t : Word → ℂ) := ∀ b, allows b.length → m b = t b

lemma clip_eq (m : Word → ℂ) : Coincide (clip m) m := by
  intro b hb
  rw [clip,if_pos hb]

variable {t : Word → ℂ}

lemma same_pair (h : Coincide m t) (a b : Word) (ha : allows (a.length + b.length)) :
    entry m a b = entry t a b := by
  induction a generalizing b with
  | nil => exact h b (by simpa only [List.length_nil,zero_add] using ha)
  | cons d a ih =>
    rcases d with ⟨l,f⟩
    rw [entry,entry]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (ih _ ?_)
    simpa only [List.length_cons,add_assoc,add_comm 1] using ha

lemma same_square (h : Coincide m t) {v : Formal} (hv : admissible v) :
    GNS.square m v = GNS.square t v := by
  apply congrArg Complex.re
  refine Finsupp.sum_congr fun a ha => Finsupp.sum_congr fun b hb => ?_
  exact congrArg _ (same_pair h a b (hv a ha b hb))

theorem same_clock (h : Coincide m t) (z y : ℂ) :
    Ward.vacuumTest m z y = Ward.vacuumTest t z y := by
  unfold Ward.vacuumTest
  rw [read_gram,read_gram]
  apply congrArg Complex.re
  refine Finsupp.sum_congr fun a ha => Finsupp.sum_congr fun b hb => ?_
  apply congrArg
  apply same_pair h
  rw [length (of_ket []) ha,length (clock z y).empty hb]
  exact .inl rfl

theorem same_error (h : Coincide m t) (z y w : ℂ) (n : ℕ) (f : Test) (s : Physical.Slot) :
    GNS.square m (Ward.equation z y w n f s (ket [])) =
      GNS.square t (Ward.equation z y w n f s (ket [])) :=
  same_square h (supported z y w n f s)

end ChargeLimit.Screen
