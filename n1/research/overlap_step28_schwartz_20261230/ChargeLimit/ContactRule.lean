import ChargeLimit.ContactInduction
import ChargeLimit.ContactAverage

/-! A contraction law on the whole exterior algebra. It characterizes
the map even at words with repetitions. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

abbrev Map (N : ℕ+) := Grassmann N →ₗ[ℂ] Grassmann N

structure Rule (t : ℂ) (F : Map N) : Prop where
  unit : F 1 = 1
  insert : ∀ p A, F (A * gluino p) = F A * gluino p +
    ∑ r, (t * C N p r) • F (Paper.deriv r A)

variable {s t : ℂ} {F G : Map N}

theorem identity (N : ℕ+) : Rule 0 (LinearMap.id : Map N) :=
  ⟨rfl, by simp⟩

theorem average_rule (N : ℕ+) : Rule 1 (average N) :=
  ⟨average_one N, by simp only [one_mul,average_gen,forall_const]⟩

theorem Rule.unique (h : Rule t F) (g : Rule t G) : F = G := by
  apply LinearMap.ext
  intro A
  induction A using lower_induction with
  | one => rw [h.unit,g.unit]
  | add X Y hx hy => rw [map_add,map_add,hx,hy]
  | smul z X hx => rw [map_smul,map_smul,hx]
  | letter X p hx hr => simp only [h.insert,g.insert,hx,hr]

theorem Rule.derivative (h : Rule t F) (q : Component N) (A : Grassmann N) :
    Paper.deriv q (F A) = F (Paper.deriv q A) := by
  induction A using lower_induction with
  | one => rw [h.unit,Paper.deriv_one,map_zero]
  | add X Y hx hy => simp only [map_add,hx,hy]
  | smul z X hx => simp only [map_smul,hx]
  | letter X p hx hr =>
    have d (Y : Grassmann N) :
        Paper.deriv q (Y * gluino p) = (if q = p then Y else 0) -
          Paper.deriv q Y * gluino p := deriv_gen q p Y
    rw [h.insert,map_add,d,d,hx,map_sub,h.insert,map_sum]
    have e : F (if q = p then X else 0) = if q = p then F X else 0 := by
      split_ifs <;> simp
    simp only [e,map_smul,hr,deriv_anti q,map_neg,smul_neg,Finset.sum_neg_distrib]
    abel

theorem Rule.comp (h : Rule s F) (g : Rule t G) : Rule (s+t) (F.comp G) where
  unit := by rw [LinearMap.comp_apply,g.unit,h.unit]
  insert p A := by
    rw [LinearMap.comp_apply,g.insert,map_add,h.insert,map_sum,add_assoc]
    simp only [LinearMap.comp_apply,g.derivative,map_smul,add_mul,add_smul,
      Finset.sum_add_distrib]

end ChargeLimit.Contact
