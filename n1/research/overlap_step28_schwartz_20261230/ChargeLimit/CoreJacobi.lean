import ChargeLimit.CoreAlgebra

/-! In two spinor components Jacobi, nilpotence and
commutation with the trace imply commutation with every
entry of the mixed bracket. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}

namespace Gaps

lemma jacobi_swap (h : A * B + B * A = 0) (k : Commute B (A*T + T*A)) :
    Commute A (B*T + T*B) := by
  have he : A*(B*T + T*B) - (B*T + T*B)*A +
      (B*(A*T + T*A) - (A*T + T*A)*B) = (A*B+B*A)*T - T*(A*B+B*A) := by
    simp only [mul_add,add_mul,mul_assoc]
    abel
  rw [h,zero_mul,mul_zero,sub_zero,k.eq,sub_self,add_zero] at he
  exact sub_eq_zero.mp he

lemma cross_self (h : A * A + A * A = 0) (T : Module.End ℂ D) :
    Commute A (A*T + T*A) := by
  rw [← two_smul ℂ,smul_eq_zero] at h
  have hs := h.resolve_left (by norm_num)
  show _ = _
  rw [mul_add,add_mul,← mul_assoc A A,hs,zero_mul,mul_assoc T,hs,mul_zero,
    zero_add,add_zero,mul_assoc]

def bracketOf (L R : Fin 2 → Module.End ℂ D) (i j : Fin 2) := L i * R j + R j * L i

theorem jacobi_two (L R : Fin 2 → Module.End ℂ D)
    (h : ∀ i j, L i * L j + L j * L i = 0)
    (ht : ∀ i, Commute (L i) (bracketOf L R 0 0 + bracketOf L R 1 1)) (i j k : Fin 2) :
    Commute (L i) (bracketOf L R j k) := by
  have hd (a b : Fin 2) : Commute (L a) (bracketOf L R b b) := by
    by_cases hab : a = b
    · subst a
      exact cross_self (h b b) _
    have hs := (ht a).sub_right (show Commute (L a) (bracketOf L R a a)
      from cross_self (h a a) _)
    fin_cases a <;> fin_cases b <;> simp_all only [Fin.zero_eta,Fin.isValue,
      Fin.mk_one,not_true_eq_false,add_sub_cancel_left,add_sub_cancel_right]
  by_cases hij : i = j
  · subst j
    exact cross_self (h i i) _
  by_cases hjk : j = k
  · subst k
    exact hd i j
  have hik : i = k := by omega
  subst k
  exact jacobi_swap (h i j) (hd j i)

end Gaps
end ChargeLimit.Heat
