import TargetReconstruction.FluxInputs.EndsProfile
import TargetReconstruction.FluxInputs.EndsCut
import TargetReconstruction.WardInputs.Orthogonal
import TargetReconstruction.WardInputs.OperatorWords

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

variable {J : V} {h : ℕ → Test} {Ω : T.domain}

/-- A charge sequence consists of real-valued tests. -/
theorem real_seq (hh : IsChargeSequence h) (R : ℕ) (x : Space) : h R x = conj (h R x) := by
  obtain ⟨_,_,_,_,_,_,e⟩ := hh
  simp [e]

/-- The field respects subtraction of tests. -/
theorem field_sub (W : Wightman o T) (v : V) (f g : Test) (ψ : T.domain) :
    T.field v (f-g) ψ = T.field v f ψ - T.field v g ψ := by
  simpa only [neg_one_smul, ← sub_eq_neg_add] using W.linear v (-1) g f ψ

/-- An odd label and its adjoint both give odd fields. -/
theorem field_odd (W : Wightman o T) (hJ : o.par J = -J) (v : V) (hv : v = J ∨ v = o.star J)
    (f : Test) (ψ : T.domain) : T.field (o.par v) f ψ = - T.field v f ψ := by
  rcases hv with rfl | rfl
  · rw [hJ]
    exact map_neg (W.labelMap f ψ) _
  let g := SectorIdentity.conjugateTest f
  have e : ∀ x, f x = conj (g x) := fun x => (starRingEnd_self_apply (f x)).symm
  have a : T.field (o.star J) f ψ = T.field (o.par (o.star (o.par J))) f ψ := by
    apply ext_inner_left ℂ
    intro x
    exact (W.adjoint J g f x ψ e).symm.trans (Ward.Operator.par_adj W J g f e x ψ)
  rw [hJ,map_neg,map_neg] at a
  have b : T.field (-o.par (o.star J)) f ψ = -T.field (o.par (o.star J)) f ψ :=
    map_neg (W.labelMap f ψ) _
  rw [b] at a
  exact neg_eq_iff_eq_neg.mp a.symm

/-- The two squared norm bounds and odd parity are the only data needed for averaging. -/
structure Estimate (T : Theory V) (X : ℕ → T.domain) : Prop where
  odd : ∀ R, T.poincare 0 (-1) (X R) = -(X R : T.H)
  bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ R, ‖X R‖ ^ 2 ≤ C * rad R ∧
    ∀ a : Spatial, ‖a‖ ≤ rad R →
    ‖T.poincare (inSpace a) 1 (X R) - X R‖ ^ 2 ≤ C * ‖a‖ ^ 2 / rad R

/-- The norm node supplies the estimates for the current and its adjoint simultaneously. -/
theorem estimate (N : NormNode) (W : Wightman o T) (reg : Regular T)
    (hJ : o.par J = -J) (hc : Commutes o T J D) (h0 : number T (D (o.star J)) = 0)
    (hh : IsChargeSequence h) (hΩ : (Ω : T.H) = T.vacuum)
    (v : V) (hv : v = J ∨ v = o.star J) : Estimate T (fun R => T.field v (h R) Ω) := by
  have vac (x : Space) (A : SL2) : T.poincare x A Ω = Ω := by rw [hΩ,W.vacuum_invariant]
  constructor
  · intro R
    rw [Ward.Orthogonal.turn_field W _ _ (vac _ _),field_odd W hJ v hv,Submodule.coe_neg]
  obtain ⟨t,b,ct,it,hb,cb,e⟩ := hh
  obtain ⟨dt,db⟩ := factors it hb (e 0)
  obtain ⟨C,hC⟩ := N V o T W reg J D hJ hc h0 Ω hΩ t dt ct it b db cb
  have le (f : Test) : ‖T.field v f Ω‖ ^ 2 ≤ size o T Ω J f := by
    rcases hv with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨|C|,abs_nonneg _,fun R => ?_⟩
  have hr := rad_pos R
  have aux (a : Spatial) (ha : ‖a‖ ≤ rad R) := hC (rad R) (rad_one _) a ha (h R)
    ((h R).compSubConstCLM ℂ (inSpace a)) (e R) (by
      intro x
      have sn : inSpace a 3 = 0 := by simp [inSpace,Fin.snoc]
      have sp (i : Fin 3) : inSpace a i.castSucc = a i := by simp [inSpace]
      simp [SchwartzMap.compSubConstCLM_apply,e,sn,sp,rad])
  refine ⟨(le _).trans ((aux 0 (by simpa using hr.le)).1.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le)),fun a ha => ?_⟩
  rw [Ward.Orthogonal.translate_field W _ _ _ (vac _ _),← Submodule.coe_sub,← field_sub W]
  exact (le _).trans ((aux a ha).2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hr.le))

end
end TargetReconstruction.Flux.Ends
