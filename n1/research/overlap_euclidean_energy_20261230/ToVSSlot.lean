import ToVSClaim

/-! The Hilbert norm of a single field insertion is continuous in its test. -/
noncomputable section
open scoped SchwartzMap
open GoT GoT.Theory
namespace EuclideanTotal
variable {T : Theory}

theorem slot_zero (b : ZeroEstimate T) (V : T.L) (v : T.U.smooth) :
    Continuous fun f : Test => (T.field V f v : T.H) := by
  obtain ⟨N,C,s,h⟩ := b V
  have bound (f : Test) : ‖(T.field V f v : T.H)‖ ≤
      (|C| * ‖(T.U.energy N v : T.H)‖) * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
    refine (h f v).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)) (norm_nonneg _)).trans_eq ?_)
    ring
  exact (SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
    (fun f : Test => (T.field V f v : T.H))
    (fun f g => by simp only [map_add,LinearMap.add_apply,Submodule.coe_add])
    (fun a f => by simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,RingHom.id_apply])
    ⟨s,_,by positivity,bound⟩).continuous

#print axioms EuclideanTotal.slot_zero
end EuclideanTotal
