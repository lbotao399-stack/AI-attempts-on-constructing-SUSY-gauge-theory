import OriginalActualNativeAliasBand948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
noncomputable section

def u (q:Fin 4→ℝ) (i:Fin 4) : ℝ := 1-Real.cos (q i)

theorem u_nonneg (q:Fin 4→ℝ) (i:Fin 4) : 0≤u q i := sub_nonneg.mpr (Real.cos_le_one _)

theorem sinSquared_u (q:Fin 4→ℝ) (i:Fin 4) :
    (Real.sin (q i))^2=2*u q i-(u q i)^2 := by
  unfold u
  nlinarith [Real.sin_sq_add_cos_sq (q i)]

/-- Literal primary Wilson symbol gap identity, equivalent to
omega²=1+(1/2) Σ_{i<j} hat(q_i)^2 hat(q_j)^2. -/
theorem omegaSquared_actual (q:Fin 4→ℝ) :
    omegaSquared q=1+2*(u q 0*u q 1+u q 0*u q 2+u q 0*u q 3+
                            u q 1*u q 2+u q 1*u q 3+u q 2*u q 3) := by
  unfold omegaSquared wilsonK
  change (-1+∑ μ,u q μ)^2+(∑ μ,(Real.sin (q μ))^2) = _
  simp only [Fin.sum_univ_four,sinSquared_u]
  ring

theorem omegaSquared_ge_one (q:Fin 4→ℝ) : 1≤omegaSquared q := by
  rw [omegaSquared_actual]
  have h (i j:Fin 4):0≤u q i*u q j:=mul_nonneg (u_nonneg q i) (u_nonneg q j)
  linarith [h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3]

theorem denominator_lower (q:Fin 4→ℝ) :
    ∑ μ,u q μ ≤ Real.sqrt (omegaSquared q)+wilsonK q := by
  have h:=Real.sqrt_le_sqrt (omegaSquared_ge_one q)
  rw [Real.sqrt_one] at h
  unfold wilsonK
  change _ ≤ Real.sqrt (omegaSquared q)+(-1+∑ μ,u q μ)
  linarith

/-- On a canonical real alias cube, denominator zero occurs
only at the original removable zero momentum. -/
theorem denominator_pos (q:Fin 4→ℝ)
    (hlo:∀ μ,0≤q μ) (hhi:∀ μ,q μ<2*Real.pi)
    (hne:∃ μ,q μ≠0) : 0<Real.sqrt (omegaSquared q)+wilsonK q := by
  obtain ⟨μ,hμ⟩:=hne
  have hp:0<u q μ := by
    unfold u
    have hcos:Real.cos (q μ)≠1 := by
      intro he
      apply hμ
      exact (Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [hlo μ,Real.pi_pos]) (hhi μ)).mp he
    exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hcos)
  have hs:0<∑ ν,u q ν :=
    Finset.sum_pos' (fun i _=>u_nonneg q i) ⟨μ,Finset.mem_univ _,hp⟩
  exact hs.trans_le (denominator_lower q)

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.omegaSquared_actual
#print axioms XuGap.OriginalActualNativeFreeMatrix948.denominator_lower
#print axioms XuGap.OriginalActualNativeFreeMatrix948.denominator_pos
