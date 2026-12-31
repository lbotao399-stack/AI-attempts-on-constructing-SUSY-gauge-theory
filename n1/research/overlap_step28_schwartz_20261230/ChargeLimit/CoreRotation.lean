import ChargeLimit.CorePolarization

/-! A single discrete rotation suffices for a one-component
probe. Only the two undotted transformation rules, modulo
the Gram radical, are needed. -/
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

def SpinTurn (G : Entries D) (q : Action D) : Prop :=
  ∃ (J : Module.End ℂ D) (c : ℂ), c ≠ 0 ∧
    (∀ x, G (J x) (J x) = 0 → G x x = 0) ∧
    (∀ x, let d := q.left 0 (J x) - c • J (q.left 0 x + q.left 1 x)
          G d d = 0) ∧
    (∀ x, let d := q.left 1 (J x) - c • J (q.left 1 x - q.left 0 x)
          G d d = 0)

lemma gram_null (C : Carrier G) (x : D) : G x x = 0 ↔ C.eval x = 0 := by
  rw [← C.form,inner_self_eq_zero]

lemma move_nil {J : Module.End ℂ D} {c : ℂ} (w : ShiftLaw G S) (h : Paired G S A T)
    (hc : c ≠ 0) (hj : ∀ x, C.eval (J x) = 0 → C.eval x = 0)
    (he : ∀ x, C.eval (A (J x)) = c • C.eval (J (B x)))
    (hn : ∀ x, C.eval ((A*A) x) = 0) (x : D) : C.eval ((B*B) x) = 0 := by
  have hm (y : D) : C.eval (A (J y)) = C.eval (c • J (B y)) := by rw [he,map_smul]
  have hz := hn (J x)
  rw [Module.End.mul_apply,h.compatible w C (hm x),map_smul,map_smul,he,
    smul_eq_zero,smul_eq_zero] at hz
  exact hj _ ((hz.resolve_left hc).resolve_left hc)

theorem one_ray_iff (b : Calculus G S q χ) (p : MatesOn G S q ⊤) (ht : SpinTurn G q) :
    Ray G S (q.left 0) (q.right 0) ↔ NoChiralFlux G q := by
  rw [← three_rays_iff b p]
  refine ⟨fun hr => ?_,fun h => h.1 0⟩
  let C := b.gram.carrier
  obtain ⟨J,c,hc,hj,h0,h1⟩ := ht
  simp only [gram_null C] at hj h0 h1
  simp only [map_sub,sub_eq_zero,map_smul,map_add] at h0 h1
  have hm (x : D) : C.eval ((q.left 0 + q.left 1) (J x)) =
      (2*c) • C.eval (J (q.left 1 x)) := by
    rw [LinearMap.add_apply,map_add,h0,h1,← smul_add,
      mul_comm,mul_smul,two_smul]
    congr 1
    abel
  have ha := (ray_iff b.shifts C (p.left 0)).mp hr
  have hs : ∀ x, C.eval (((q.left 0 + q.left 1)*(q.left 0 + q.left 1)) x) = 0 := by
    apply move_nil b.shifts (p.left 0) hc hj _ ha
    simpa only [LinearMap.add_apply,map_add] using h0
  have hp := (p.left 0).add b.shifts (p.left 1)
  have hd := move_nil (B := q.left 1) b.shifts hp (mul_ne_zero two_ne_zero hc) hj hm hs
  refine ⟨fun i => ?_,(ray_iff b.shifts C hp).mpr hs⟩
  fin_cases i
  · exact hr
  · exact (ray_iff b.shifts C (p.left 1)).mpr hd

end Gaps
end ChargeLimit.Heat
