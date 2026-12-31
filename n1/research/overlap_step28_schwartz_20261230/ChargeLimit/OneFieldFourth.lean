import ChargeLimit.OneFieldBalance
import ChargeLimit.ScreenOrders

/-! The Gram comparison depends on orders two and four only. The off-diagonal signs and conjugation are those of the literal two charge actions. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

variable {m' : Word → ℂ}

lemma grade_left (z y : ℂ) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) :
    actL z y i n d f ∈ Screen.grade 2 :=
  ((Screen.left z y i (innerIndex n)).bracket (Screen.raises_prepend d f) (sign (parity d))).empty

lemma grade_right (z y : ℂ) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test) :
    actR z y i n d f ∈ Screen.grade 2 :=
  ((Screen.right z y i (innerIndex n)).bracket (Screen.raises_prepend d f) (sign (parity d))).empty

lemma fourth_pair (h : ∀ b : Word, b.length = 4 → m b = m' b)
    (a b : Word) (ha : a.length + b.length = 4) : entry m a b = entry m' a b := by
  induction a generalizing b with
  | nil => exact h b (by simpa only [List.length_nil,zero_add] using ha)
  | cons d a ih =>
    rcases d with ⟨l,f⟩
    rw [entry,entry]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (ih _ ?_)
    simpa only [List.length_cons,add_assoc,add_comm 1] using ha

lemma fourth (h : ∀ b : Word, b.length = 4 → m b = m' b)
    {u v : Formal} (hu : u ∈ Screen.grade 2) (hv : v ∈ Screen.grade 2) :
    gram (entry m) u v = gram (entry m') u v := by
  refine Finsupp.sum_congr fun a ha => Finsupp.sum_congr fun b hb => ?_
  exact congrArg _ (fourth_pair h a b (by rw [Screen.length hu ha,Screen.length hv hb]))

theorem balance_congr (h₂ : Match m m') (h₄ : ∀ b : Word, b.length = 4 → m b = m' b) :
    Balance B m z y ↔ Balance B m' z y := by
  unfold Balance
  refine forall_congr' fun d => forall_congr' fun n => forall_congr' fun f =>
    forall_congr' fun i => forall_congr' fun j => ?_
  rw [fourth h₄ (grade_right z y i n d f) (grade_right z y j n d f),
    fourth h₄ (grade_left z y j n d f) (grade_left z y i n d f)]
  simp only [h₂.vector]

end ChargeLimit.OneField
