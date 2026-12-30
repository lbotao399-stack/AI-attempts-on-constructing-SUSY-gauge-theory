import Recon.Proof.InsertionTools

/-! # The node `Insertion`

Induction over the number of fields, for every weight `ρ` of the first translation and every smooth vector `w` on the left. The first field goes to
the left side by `field_star`, so no operator has to commute with an integral. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Ins

variable {T : Theory}

/-- Translation of one test function. -/
abbrev sh (a : E4) : Test →L[ℂ] Test := SchwartzMap.compSubConstCLM ℂ a

theorem move_field (h : FieldLaws T) (V : T.L) (g : Test) (x : E4) (v : T.U.smooth) :
    T.U.trans x (T.field V g v) = (T.field V (sh x g) (T.U.move x v) : T.H) :=
  h.field_trans V x g _ (fun y => by simp) v

/-- The integral over the first point is separate. -/
theorem integral_cons {n : ℕ} {F : (Fin (n + 1) → E4) → ℂ} (hF : Integrable F) :
    ∫ a, F a = ∫ x : E4, ∫ b : Fin n → E4, F (Fin.cons x b) := by
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E4) 0).symm
  have e (p : E4 × (Fin n → E4)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E4) 0).symm p = Fin.cons p.1 p.2 :=
    Fin.insertNth_zero' _ _
  have i := (m.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  rw [← m.integral_comp' F]
  simp only [Function.comp_def, e] at i ⊢
  exact integral_prod _ i

/-- A smear between translated vectors. -/
theorem smear_inner (s : Test) (x : E4) (w : T.H) (c : T.U.smooth) :
    ∫ y, sh x s y * ⟪w, T.U.trans y (c : T.H)⟫_ℂ = ⟪w, T.U.trans x (Energy.act T.U s c : T.H)⟫_ℂ := by
  have i := integral_inner (𝕜 := ℂ) (T.U.smear_integrable (sh x s) (c : T.H)) w
  simp only [inner_smul_right] at i
  rw [i]
  exact congrArg (fun v => ⟪w, v⟫_ℂ) (Band.trans_smear T.U s (c : T.H) x).symm

theorem average (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) (h : FieldLaws T) (vac : ∀ x, T.U.trans x T.Ω = T.Ω) :
    ∀ (n : ℕ) (V : Fin (n + 1) → T.L) (f : Fin (n + 1) → Test) (s : Fin n → Test) (ρ : Test) (w : T.U.smooth),
      ∫ a : Fin (n + 1) → E4, (ρ (a 0) * ∏ j : Fin n, s j (a j.succ - a j.castSucc)) *
        ⟪(w : T.H), ((List.ofFn fun j => T.field (V j) (sh (a j) (f j))).prod T.Ω : T.H)⟫_ℂ =
      ∫ x, ρ x * ⟪(w : T.H), T.U.trans x (chain T n V f s : T.H)⟫_ℂ
  | 0, V, f, s, ρ, w => by
    rw [← (volume_preserving_funUnique (Fin 1) E4).integral_comp' fun x => ρ x * ⟪(w : T.H), T.U.trans x (chain T 0 V f s : T.H)⟫_ℂ]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have m : T.U.move (a 0) T.Ω = T.Ω := Subtype.ext (vac _)
    have e : (chain T 0 V f s : T.H) = T.field (V 0) (f 0) T.Ω := rfl
    show _ = ρ (a 0) * ⟪(w : T.H), T.U.trans (a 0) (chain T 0 V f s : T.H)⟫_ℂ
    rw [e, move_field h, m]
    simp
  | n + 1, V, f, s, ρ, w => by
    rw [integral_cons (integrand_integrable hP hA hS h V f s ρ (w : T.H))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have st (v : T.U.smooth) := h.field_star (V 0) (sh x (f 0)) (GoT.cj (sh x (f 0))) (fun _ => rfl) v w
    have ih := average hP hA hS h vac n (fun j => V j.succ) (fun j => f j.succ) (fun j => s j.succ) (sh x (s 0))
      (T.field (T.star (V 0)) (GoT.cj (sh x (f 0))) w)
    show ∫ b : Fin (n + 1) → E4, _ = ρ x * ⟪(w : T.H), T.U.trans x (T.field (V 0) (f 0) (Energy.act T.U (s 0) _) : T.H)⟫_ℂ
    rw [move_field h, st]
    refine Eq.trans ?_ (congrArg (ρ x * ·) (ih.trans (smear_inner (s 0) x _ _)))
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ (n := n),
      Fin.castSucc_zero, ← Fin.succ_castSucc, SchwartzMap.compSubConstCLM_apply, st]
    ring

end Recon.Ins

namespace Recon

/-- **The node `Insertion`.** -/
theorem insertion_of (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) : Insertion := fun T hT n V f s ρ hρ => by
  refine (Ins.average hP hA hS hT.laws hT.vacuum_trans n V f s ρ T.Ω).trans ?_
  have e (x : E4) : ⟪(T.Ω : T.H), T.U.trans x (chain T n V f s : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (chain T n V f s : T.H)⟫_ℂ := by
    rw [Move.inner_trans, hT.vacuum_trans]
  simp only [e]
  rw [integral_mul_const, hρ, one_mul]

example (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) : Insertion := insertion_of hP hA hS

end Recon

