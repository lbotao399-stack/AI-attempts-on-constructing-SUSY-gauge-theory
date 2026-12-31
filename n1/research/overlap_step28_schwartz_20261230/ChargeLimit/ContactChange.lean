import ChargeLimit.ContactRule

/-! Diagonal changes of frame. This includes the square-root change of
scale and the discrete chiral rotation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

def frame (f : Component N → ℂ) := Paper.subst (Matrix.diagonal f)

lemma frame_gen (f : Component N → ℂ) (p : Component N) :
    frame f (gluino p) = f p • gluino p := subst_diagonal _ _

lemma frame_deriv (f : Component N → ℂ) (p : Component N) (A : Grassmann N) :
    Paper.deriv p (frame f A) = f p • frame f (Paper.deriv p A) := deriv_diagonal f p A

lemma frame_cancel {f g : Component N → ℂ} (hi : ∀ p, f p * g p = 1) (A : Grassmann N) :
    frame g (frame f A) = A := by
  rw [frame,frame,subst_comp,diagonal_mul_diagonal]
  simp only [hi,diagonal_one,subst_one]

variable {s t : ℂ} {F : Map N}

theorem Rule.change (h : Rule s F) {f g : Component N → ℂ}
    (hi : ∀ p, f p * g p = 1)
    (hc : ∀ p r, f p * (s * C N p r * f r) = t * C N p r) :
    Rule t ((frame g).toLinearMap.comp (F.comp (frame f).toLinearMap)) where
  unit := by simp [h.unit]
  insert p A := by
    change frame g (F (frame f (A * gluino p))) = frame g (F (frame f A)) * gluino p +
      ∑ r, (t * C N p r) • frame g (F (frame f (Paper.deriv r A)))
    rw [map_mul (frame f),frame_gen,mul_smul_comm,map_smul,h.insert,map_smul,
      map_add,map_mul,frame_gen,smul_add,mul_smul_comm,smul_smul,hi,one_smul,
      map_sum,Finset.smul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
    rw [frame_deriv,map_smul,map_smul,map_smul,smul_smul,smul_smul]
    congr 1
    rw [mul_assoc, hc]

theorem exists_map (N : ℕ+) (t : ℂ) : ∃ F : Map N, Rule t F := by
  by_cases ht : t = 0
  · exact ⟨_,ht.symm ▸ identity N⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t (n:=2) (by decide)
  have hn : z ≠ 0 := by
    rintro rfl
    exact ht (by simpa using hz.symm)
  refine ⟨_,(average_rule N).change (f:=fun _ => z) (g:=fun _ => z⁻¹)
    (fun _ => mul_inv_cancel₀ hn) ?_⟩
  intro p r
  rw [← hz]
  ring

end ChargeLimit.Contact
