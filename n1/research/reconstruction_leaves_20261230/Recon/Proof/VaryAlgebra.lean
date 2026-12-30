import Recon.Stmt.Charges
import Recon.Proof.StateCell

/-! # The algebra of the variations, and their adjoint -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Sectors Recon

namespace Recon.Charge

variable {T : Theory}

theorem op_single (V : T.L) (h : Test) (l : List (T.L × Test)) (c : ℂ) :
    op V h (Finsupp.single l c) = Finsupp.single ((V, h) :: l) c := by
  rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The product rule on combinations. -/
theorem vary_op (d : Module.End ℂ T.L) (V : T.L) (h : Test) (X : Combo T) :
    vary d (op V h X) = op (d V) h X + op (T.par V) h (vary d X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, a, b]; abel
  | single l c =>
    rw [op_single, op_single, vary, Finsupp.linearCombination_single, Finsupp.linearCombination_single, varyWord, smul_add, map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mom_op (μ : Fin 4) (V : T.L) (h : Test) (X : Combo T) :
    mom μ (op V h X) = op V h (mom μ X) + op V (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} h) X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, a, b]; abel
  | single l c =>
    rw [op_single, op_single, mom, Finsupp.linearCombination_single, Finsupp.linearCombination_single, momWord, smul_add, map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Induction on combinations: the empty word and one more letter. -/
theorem combo_induction {p : Combo T → Prop} (h0 : p 0) (ha : ∀ X Y, p X → p Y → p (X + Y)) (hs : ∀ (c : ℂ) X, p X → p (c • X))
    (h1 : p (Finsupp.single [] 1)) (ho : ∀ V h X, p X → p (op V h X)) (X : Combo T) : p X := by
  induction X using Finsupp.induction_linear with
  | zero => exact h0
  | add X Y a b => exact ha X Y a b
  | single l c =>
    have : p (Finsupp.single l 1) := by
      induction l with
      | nil => exact h1
      | cons q l ih => rw [← op_single]; exact ho q.1 q.2 _ ih
    simpa using hs c _ this

theorem vary_nil (d : Module.End ℂ T.L) : vary d (Finsupp.single [] 1) = 0 := by
  rw [vary, Finsupp.linearCombination_single, varyWord, smul_zero]

theorem mom_nil (μ : Fin 4) : mom (T := T) μ (Finsupp.single [] 1) = 0 := by
  rw [mom, Finsupp.linearCombination_single, momWord, smul_zero]

/-- **N4.** -/
theorem varyMom : VaryMom := by
  intro T d μ X
  induction X using combo_induction with
  | h0 => simp
  | ha X Y a b => simp only [map_add, a, b]
  | hs c X a => simp only [map_smul, a]
  | h1 => rw [mom_nil, vary_nil, map_zero, map_zero]
  | ho V h X ih => rw [mom_op, map_add, vary_op, vary_op, vary_op, map_add, mom_op, mom_op, ih]; abel

/-- **N5.** Already in the package. -/
theorem vecMom : VecMom := fun _ hF μ X => Fib.vec_mom hF μ X

/-- **N1.** -/
theorem starLaws : StarLaws := by
  intro T hF hR inj
  have ext0 (V W : T.L) (h : ∀ (f : Test) (v w : T.U.smooth), ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ = ⟪(w : T.H), (T.field W f v : T.H)⟫_ℂ) : V = W := by
    refine sub_eq_zero.1 (inj _ fun f _ => LinearMap.ext fun v => ?_)
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
    refine Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_))
    have := h f v (T.field V f v - T.field W f v)
    rwa [← sub_eq_zero, ← inner_sub_right, Submodule.coe_sub] at this
  have cc (f : Test) : ∀ x, f x = conj (Deriv.cj f x) := fun x => by rw [Deriv.cj_apply, Complex.conj_conj]
  have hs (V : T.L) (f : Test) := adjoint_left hF V (Deriv.cj f) f (cc f)
  refine ⟨fun V => ext0 _ _ fun f v w => ?_, fun V => ext0 _ _ fun f v w => ?_⟩
  · rw [← hs, hF.field_star V f (Deriv.cj f) (fun _ => rfl)]
  · -- the rotation by `2π`
    let G (x : T.U.smooth) : T.U.smooth := ⟨T.U.lor (-1) x, PoincareRep.lor_mem x.2 _⟩
    have GG (x : T.U.smooth) : G (G x) = x := Subtype.ext (by
      change T.U.lor (-1) (T.U.lor (-1) (x : T.H)) = x
      have k (A : SL2) : T.U.lor A (T.U.lor A⁻¹ (x : T.H)) = x := by simp
      simpa using k (-1))
    have mv (V : T.L) (f : Test) (v : T.U.smooth) : T.field (T.par V) f v = G (T.field V f (G v)) := by
      have := hR.field_lor V (-1) (-1) f f conj_neg_one (fun x => by rw [lorentz_neg_one]) (G v)
      refine (Subtype.ext (this.trans ?_)).symm
      change (T.field (T.par V) f (G (G v)) : T.H) = _
      rw [GG]
    have sw (x y : T.U.smooth) : ⟪(x : T.H), (G y : T.H)⟫_ℂ = ⟪(G x : T.H), (y : T.H)⟫_ℂ := by
      have := (T.U.lor (-1)).inner_map_map (G x : T.H) (y : T.H)
      rw [← this]
      change _ = ⟪(G (G x) : T.H), (G y : T.H)⟫_ℂ
      rw [GG]
    rw [← hs, mv, mv, ← sw, hs, sw]

/-! ## N3 -/

/-- The derivative of a label is a combination of derivatives of the test function, with the factors of `momWord`. -/
theorem field_dd (hF : Fields T) (α α' : Fin 2) (V : T.L) (h : Test) : T.field ((T.a : ℂ) • T.dd α α' V) h =
    ∑ μ, (-((T.a : ℂ) * tm μ α α' * (if μ = 0 then -I else -1) / pc μ)) • T.field V (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} h) := by
  have n (μ : Fin 4) : pc μ ≠ 0 := by unfold pc; split_ifs <;> simp
  rw [Theory.dd, LinearMap.sum_apply, Finset.smul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    hF.field_der V μ h (∂_{EuclideanSpace.single μ (1 : ℝ)} h) (fun _ => rfl), map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have := n μ
  field_simp

theorem varyAlgebra : VaryAlgebra := by
  intro T v α α'
  refine ⟨fun μ => -((T.a : ℂ) * tm μ α α' * (if μ = 0 then -I else -1) / pc μ), fun X => ?_⟩
  have hF := v.fields
  induction X using combo_induction with
  | h0 => simp
  | ha X Y a b =>
    simp only [map_add, smul_add, Finset.sum_add_distrib] at a b ⊢
    rw [← a, ← b]; abel
  | hs c X a =>
    simp only [map_smul, map_add] at a ⊢
    simp only [smul_comm _ c]
    rw [← Finset.smul_sum, ← a, smul_add]
  | h1 =>
    rw [vary_nil, vary_nil, map_zero, map_zero, add_zero, map_zero, vec_single, one_smul]
    symm
    refine Finset.sum_eq_zero fun μ _ => ?_
    have : word (whole T) [] = T.Ω := by simp [Sectors.word]
    rw [this, momentum_vacuum hF, smul_zero]
  | ho V h X ih =>
    have pm (μ : Fin 4) : T.U.P μ (vec (whole T) (op V h X)) =
        T.field V h (T.U.P μ (vec (whole T) X)) + T.field V (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} h) (vec (whole T) X) := by
      rw [← vecMom T hF, mom_op, map_add, vec_op, vec_op, vecMom T hF]
    simp only [pm, smul_add, Finset.sum_add_distrib]
    have e1 := LinearMap.congr_fun (field_dd hF α α' V h) (vec (whole T) X)
    rw [LinearMap.sum_apply] at e1
    simp only [LinearMap.smul_apply] at e1
    rw [← e1, ← v.mixed]
    have e2 := congrArg (T.field V h) ih
    rw [map_sum] at e2
    simp only [map_smul] at e2
    rw [← e2]
    have vo (W : T.L) (f : Test) (Z : Combo T) : vec (whole T) (op W f Z) = T.field W f (vec (whole T) Z) := vec_op (whole T) W f Z
    simp only [vary_op, map_add, vo, Sectors.par_par, (v.odd α V).1, (v.odd α' V).2, map_neg, LinearMap.neg_apply, LinearMap.add_apply]
    abel

/-! ## Compact supports -/

theorem cpt_induction {p : Combo T → Prop} (h0 : p 0) (ha : ∀ X Y, p X → p Y → p (X + Y)) (hs : ∀ (c : ℂ) X, p X → p (c • X))
    (h1 : p (Finsupp.single [] 1)) (ho : ∀ V (h : Test) X, HasCompactSupport h → X ∈ cpt T → p X → p (op V h X)) {X : Combo T} (hX : X ∈ cpt T) : p X := by
  rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _] at hX
  induction hX using Submodule.span_induction with
  | zero => exact h0
  | add X Y _ _ a b => exact ha X Y a b
  | smul c X _ a => exact hs c X a
  | mem X hX =>
    obtain ⟨l, hl, rfl⟩ := hX
    induction l with
    | nil => exact h1
    | cons q l ih =>
      have hl' : ∀ p ∈ l, HasCompactSupport p.2 := fun p hp => hl p (List.mem_cons_of_mem q hp)
      show p (Finsupp.single (q :: l) 1)
      rw [← op_single]
      exact ho q.1 q.2 _ (hl q List.mem_cons_self) (Finsupp.single_mem_supported ℂ _ hl') (ih hl')

theorem vary_cpt (d : Module.End ℂ T.L) {X : Combo T} (hX : X ∈ cpt T) : vary d X ∈ cpt T := by
  refine cpt_induction (p := fun X => vary d X ∈ cpt T) (by simp) (fun X Y a b => ?_) (fun c X a => ?_) ?_ (fun V h X hh hX a => ?_) hX <;> beta_reduce
  · rw [map_add]; exact Submodule.add_mem _ a b
  · rw [map_smul]; exact Submodule.smul_mem _ c a
  · rw [vary_nil]; exact Submodule.zero_mem _
  · rw [vary_op]; exact Submodule.add_mem _ (op_mem hh hX) (op_mem hh a)

theorem mom_cpt (μ : Fin 4) {X : Combo T} (hX : X ∈ cpt T) : mom μ X ∈ cpt T := by
  refine cpt_induction (p := fun X => mom μ X ∈ cpt T) (by simp) (fun X Y a b => ?_) (fun c X a => ?_) ?_ (fun V h X hh hX a => ?_) hX <;> beta_reduce
  · rw [map_add]; exact Submodule.add_mem _ a b
  · rw [map_smul]; exact Submodule.smul_mem _ c a
  · rw [mom_nil]; exact Submodule.zero_mem _
  · rw [mom_op]
    refine Submodule.add_mem _ (op_mem hh a) (op_mem ?_ hX)
    have : HasCompactSupport fun x => fderiv ℝ h x (EuclideanSpace.single μ 1) :=
      (hh.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E4 →L[ℝ] ℂ => L (EuclideanSpace.single μ 1)) rfl
    exact this.comp_left (g := fun z => -(pc μ) • z) (smul_zero _)

theorem en_cpt (k : ℕ) {X : Combo T} (hX : X ∈ cpt T) : en k X ∈ cpt T := by
  induction k generalizing X with
  | zero => simpa [en] using hX
  | succ k ih =>
    rw [show en (k + 1) X = en k (X + mom 0 X) by simp only [en, pow_succ]; rfl]
    exact ih (Submodule.add_mem _ hX (mom_cpt 0 hX))

/-! ## N2 from N1 -/

theorem varied_eq (d : Module.End ℂ T.L) (pre l : List (T.L × Test)) : varied d (vev T) pre l =
    ⟪(T.Ω : T.H), ((pre.map fun p => T.field p.1 p.2).prod (vec (whole T) (varyWord d l)) : T.H)⟫_ℂ := by
  induction l generalizing pre with
  | nil => simp [varied, varyWord]
  | cons p l ih =>
    obtain ⟨V, g⟩ := p
    rw [varied, ih, varyWord, map_add, vec_single, one_smul, vec_op, map_add, Submodule.coe_add, inner_add_right]
    congr 1
    · simp [vev, Sectors.word]
    · simp

/-- The total variation is zero on combinations. -/
theorem total_vec {d : Module.End ℂ T.L} (t : ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → varied d (vev T) [] l = 0) {X : Combo T}
    (hX : X ∈ cpt T) : ⟪(T.Ω : T.H), (vec (whole T) (vary d X) : T.H)⟫_ℂ = 0 := by
  rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _] at hX
  induction hX using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ a b => rw [map_add, map_add, Submodule.coe_add, inner_add_right, a, b, add_zero]
  | smul c X _ a => rw [map_smul, map_smul, Submodule.coe_smul, inner_smul_right, a, mul_zero]
  | mem X hX =>
    obtain ⟨l, hl, rfl⟩ := hX
    have := t l hl
    rw [varied_eq] at this
    simpa [vary, Finsupp.linearCombination_single] using this

/-- **N2 from N1.** No reversed word is needed: one letter of `Y` at a time goes to the other side. -/
theorem varyAdjoint_of (st : StarLaws) : VaryAdjoint := by
  intro T v α X hX Y hY
  have hF := v.fields
  obtain ⟨-, sp⟩ := st T hF v.rel v.inj
  suffices ∀ X ∈ cpt T, ⟪(vec (whole T) Y : T.H), (vec (whole T) (vary (T.δb α) X) : T.H)⟫_ℂ =
      -⟪(vec (whole T) (vary (T.δ α) Y) : T.H), (vec (whole T) X : T.H)⟫_ℂ from this X hX
  refine cpt_induction (p := fun Y => ∀ X ∈ cpt T, ⟪(vec (whole T) Y : T.H), (vec (whole T) (vary (T.δb α) X) : T.H)⟫_ℂ =
      -⟪(vec (whole T) (vary (T.δ α) Y) : T.H), (vec (whole T) X : T.H)⟫_ℂ) (by simp) (fun Y Y' a b X hX => ?_) (fun c Y a X hX => ?_)
      (fun X hX => ?_) (fun V h Y hh _ ih X hX => ?_) hY
  · simp only [map_add, Submodule.coe_add, inner_add_left, a X hX, b X hX]; ring
  · simp only [map_smul, Submodule.coe_smul, inner_smul_left, a X hX]; ring
  · have : word (whole T) [] = T.Ω := by simp [Sectors.word]
    rw [vary_nil, map_zero, vec_single, one_smul, this, total_vec (fun l hl => (v.total α l hl).2) hX]
    simp
  · have hc : HasCompactSupport (Deriv.cj h) := hh.comp_left (g := conj) (map_zero _)
    have adj (W : T.L) (x y : T.U.smooth) := adjoint_left hF W h (Deriv.cj h) (fun _ => rfl) x y
    have i := ih (op (T.star (T.par V)) (Deriv.cj h) X) (op_mem hc hX)
    rw [vary_op, map_add, vec_op, vec_op, vec_op, Submodule.coe_add, inner_add_right] at i
    rw [sp, Sectors.par_par, ← sp, ← v.star, ← adj, ← adj, ← adj] at i
    rw [vary_op, map_add, vec_op, vec_op, vec_op, Submodule.coe_add, inner_add_left]
    linear_combination i

end Recon.Charge

#print axioms Recon.Charge.varyMom
#print axioms Recon.Charge.vecMom
#print axioms Recon.Charge.starLaws
#print axioms Recon.Charge.varyAlgebra
#print axioms Recon.Charge.varyAdjoint_of
