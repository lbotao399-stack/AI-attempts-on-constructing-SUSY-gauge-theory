import Mathlib

namespace XuGap.MagneticQuaternionLine947
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup F] [Module ℂ F]
local notation "⟪" x ", " y "⟫" => @inner ℂ E _ x y

/-- A nonzero complex-linear intertwiner out of one quaternionic line is
injective. The hypotheses on J, its mate in the codomain and the intertwiner
are the actual finite zero-mode properties required in the Landau Schur step. -/
theorem quaternion_line_injective
    (J : E → E) (J' : F → F)
    (hJ : ∀ x y, ⟪J x,J y⟫ = star ⟪x,y⟫)
    (hJ2 : ∀ x, J (J x) = -x) (hJ'0 : J' 0 = 0)
    (hdim : Module.finrank ℂ E = 2)
    (T : E →ₗ[ℂ] F) (hT : T ≠ 0) (hTJ : ∀ x, T (J x) = J' (T x)) :
    Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hback : ⟪J x,x⟫ = 0 := by
    have h := hJ x (J x)
    rw [hJ2,inner_neg_right] at h
    have hh : star ⟪x,J x⟫ = ⟪J x,x⟫ := inner_conj_symm _ _
    rw [hh] at h
    linear_combination (-1/2 : ℂ)*h
  have hJx : J x ≠ 0 := by
    intro h
    have hh := hJ x x
    have hcself : star ⟪x,x⟫ = ⟪x,x⟫ := inner_conj_symm _ _
    rw [h,inner_zero_left,hcself] at hh
    exact hn (inner_self_eq_zero.mp hh.symm)
  let u : Fin 2 → E := ![x,J x]
  have hu : LinearIndependent ℂ u := by
    apply linearIndependent_fin2.mpr
    constructor
    · simpa [u] using hJx
    · intro a ha
      change a • J x = x at ha
      have hself : ⟪x,x⟫ = 0 := by
        calc
          _ = ⟪a • J x,x⟫ := by rw [ha]
          _ = 0 := by rw [inner_smul_left,hback,mul_zero]
      exact hn (inner_self_eq_zero.mp hself)
  have hSpan : Submodule.span ℂ (Set.range u) = ⊤ :=
    hu.span_eq_top_of_card_eq_finrank (by simp [hdim])
  have hTxn : T (J x) = 0 := by rw [hTJ,hx,hJ'0]
  have hsub : Submodule.span ℂ (Set.range u) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · simpa [u] using hx
    · simpa [u] using hTxn
  rw [hSpan] at hsub
  have hker : LinearMap.ker T = ⊤ := top_unique hsub
  exact hT (LinearMap.ker_eq_top.mp hker)

/-- For the 2-to-6 finite zero-mode block, injection leaves exactly four
cokernel coordinates. The complement inverse / analytic Schur estimates
remain a separate theorem. -/
theorem quaternion_line_cokernel_four
    [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] F) (hT : Function.Injective T)
    (hE : Module.finrank ℂ E = 2) (hF : Module.finrank ℂ F = 6) :
    Module.finrank ℂ (F ⧸ LinearMap.range T) = 4 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  rw [LinearMap.finrank_range_of_inj hT,hE,hF] at h
  omega

end XuGap.MagneticQuaternionLine947

#print axioms XuGap.MagneticQuaternionLine947.quaternion_line_injective
#print axioms XuGap.MagneticQuaternionLine947.quaternion_line_cokernel_four
