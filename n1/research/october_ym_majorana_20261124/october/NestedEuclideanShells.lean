-- SPDX-License-Identifier: Apache-2.0
import TranslationShells
import EuclideanShellAlgebra
import YM.Work.A10

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Table Set MeasureTheory
open scoped Topology BigOperators

variable {G : Gauge} {C : Family G} {o : Extraction.Order}
    {S : Table C.book} (F : Spec.Final C o S)

private theorem exchange_central (i : F.α.space.X) {n d e : ℕ} {x : Points (n+1)}
    {y : E4} (hy : Points.cons y x ∈ conf _) (q : Fin n → S.Tag)
    (A : S.Field d) (B : S.Field e) :
    S.useAt (F.α.ensemble i) (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x))
        (Fin.cons ⟨e,B⟩ (Fin.cons ⟨d,A⟩ q)) =
      S.useAt (F.α.ensemble i) (Points.cons y x)
        (Fin.cons ⟨d,A⟩ (Fin.cons ⟨e,B⟩ q)) := by
  let W : Fin (n+2) → S.Tag := Fin.cons ⟨d,A⟩ (Fin.cons ⟨e,B⟩ q)
  have hperm := S.class_perm _ (F.phase.phase.states i).laws.toSymmetric
    (Work.A01.exchangeFirst n) hy W
  convert hperm using 2
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [W, Work.A01.exchangeFirst]
  · refine Fin.cases ?_ (fun k => ?_) l
    · simp [W, Work.A01.exchangeFirst]
    · simp only [W, Function.comp_apply, Work.A01.exchangeFirst]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k.succ)
        (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero k))]
      simp

/-- Actual outer angular and inner translation integrations in one phase. -/
theorem outer_rotation_inner_translation (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ)
    (hn : ∀ (u : Axis) (y : E4), Analysis.D (basis u) χ y ≠ 0 →
      Window (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)) ψ)
    (g : Ortho.Skew) (a : Axis) (B : S.Field d) :
    - ∑ u : Axis, ∑ v : Axis, ∫ y : E4,
      ((Analysis.D (basis u) χ y * M4.move g.val (y - x 0) v : ℝ) : ℂ) *
      shellGrad (F.α.ensemble i) F.sector.energy ψ a
        (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x))
        (Fin.cons ⟨4,F.sector.energy u v⟩ q) B =
    shellSpin (F.α.ensemble i) F.sector.energy χ g x q (F.sector.derivatives.deriv d a B) := by
  unfold shellSpin
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : Analysis.D (basis u) χ y = 0
  · simp [h]
  have hy := Work.A01.separated_of_D hx hχ h
  have hz := Points.rearrange_in (Work.A01.exchangeFirst n) hy
  apply congrArg (fun t : ℂ => _ * t)
  exact ((F.phase.phase.flux i).translation hz _ (hn u y h) a d B).trans
    (exchange_central F i hy q _ _)

/-- Actual outer translation and inner angular integrations in one phase. -/
theorem outer_translation_inner_rotation (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ)
    (hn : ∀ (u : Axis) (y : E4), Analysis.D (basis u) χ y ≠ 0 →
      Window (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)) ψ)
    (a : Axis) (g : Ortho.Skew) (B : S.Field d) :
    - ∑ u : Axis, ∫ y : E4, ((Analysis.D (basis u) χ y : ℝ) : ℂ) *
      shellSpin (F.α.ensemble i) F.sector.energy ψ g
        (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x))
        (Fin.cons ⟨4,F.sector.energy u a⟩ q) B =
    shellGrad (F.α.ensemble i) F.sector.energy χ a x q (F.sector.turns.lie d g B) := by
  unfold shellGrad
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro u _
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : Analysis.D (basis u) χ y = 0
  · simp [h]
  have hy := Work.A01.separated_of_D hx hχ h
  have hz := Points.rearrange_in (Work.A01.exchangeFirst n) hy
  apply congrArg (fun t : ℂ => _ * t)
  exact ((F.phase.phase.flux i).rotation hz _ (hn u y h) g d B).trans
    (exchange_central F i hy q _ _)

-- Fixing an entire spectator word makes its central insertion linear.
private def castField {d k : ℕ} (h : d = k) : S.Field d →ₗ[ℂ] S.Field k :=
  h ▸ LinearMap.id

private theorem castField_eq {d k : ℕ} (h : d = k) (v : S.Field d) :
    castField h v = cast (congrArg (Field S) h) v := by subst k; rfl

private def phaseSlot {n : ℕ} (T : Table C.book) (q : Fin n → S.Tag)
    (x : Points n) (i : Fin n) (d : ℕ) : S.Field d →ₗ[ℂ] ℂ := by
  classical
  let t := Function.update q i (⟨d,(0 : S.Field d)⟩ : S.Tag)
  have hi : (t i).1 = d := by simp [t]
  let f := (S.classMoment T (fun j => (t j).1) x).toLinearMap (fun j => (t j).2) i
  exact f.comp (castField hi.symm)

private theorem phaseSlot_apply {n : ℕ} (T : Table C.book) (q : Fin n → S.Tag)
    (x : Points n) (i : Fin n) (d : ℕ) (v : S.Field d) :
    phaseSlot T q x i d v = S.useAt T x (Function.update q i ⟨d,v⟩) := by
  classical
  let t := Function.update q i (⟨d,(0:S.Field d)⟩ : S.Tag)
  have hi : d=(t i).1 := by simp [t]
  let w : S.Field (t i).1 := cast (congrArg (Field S) hi) v
  let s := Function.update (fun j => (t j).2) i w
  have hf : (fun j => (⟨(t j).1,s j⟩ : S.Tag)) = Function.update q i ⟨d,v⟩ := by
    funext j
    by_cases h : j=i
    · subst j
      simp only [s,Function.update_self]
      exact Sigma.ext hi.symm (cast_heq _ v)
    · simp [s,t,h]
  rw [← hf]
  unfold phaseSlot useAt
  rw [LinearMap.comp_apply]
  change ((S.classMoment T (fun j => (t j).1) x).toLinearMap _ i) (castField hi v) = _
  rw [castField_eq]
  rfl

/-- The difference of the outer angular and translation actions in the two
nested shell formulas reads the translation of the rotated coordinate axis. -/
theorem mixed_stress_shell_commutator (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ : E4 → ℝ} (hχ : Window x χ) (a : Axis) (g : Ortho.Skew) (B : S.Field d) :
    shellSpin (F.α.ensemble i) F.sector.energy χ g x q (F.sector.derivatives.deriv d a B) -
    shellGrad (F.α.ensemble i) F.sector.energy χ a x q (F.sector.turns.lie d g B) =
    ∑ k : Axis, ((g.val k a : ℝ) : ℂ) *
        shellGrad (F.α.ensemble i) F.sector.energy χ k x q B := by
  let U := phaseSlot (F.α.ensemble i) (Fin.cons ⟨d+1,(0 : S.Field (d+1))⟩ q) x 0 (d+1)
  have hu (Y : S.Field (d+1)) : U Y = S.useAt (F.α.ensemble i) x (Fin.cons ⟨d+1,Y⟩ q) := by
    rw [show U Y = _ from phaseSlot_apply .., Fin.update_cons_zero]
  rw [(F.phase.phase.flux i).rotation hx q hχ g, (F.phase.phase.flux i).translation hx q hχ a]
  simp_rw [(F.phase.phase.flux i).translation hx q hχ, ← hu]
  rw [← map_sub, rotation_translation_bracket F d a g B, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul]

/-- Actual outer angular and inner angular integrations in one phase. -/
theorem nested_rotation_shells (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ ψ : E4 → ℝ} (hχ : Window x χ)
    (hn : ∀ (u : Axis) (y : E4), Analysis.D (basis u) χ y ≠ 0 →
      Window (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x)) ψ)
    (g h : Ortho.Skew) (B : S.Field d) :
    - ∑ u : Axis, ∑ v : Axis, ∫ y : E4,
      ((Analysis.D (basis u) χ y * M4.move g.val (y - x 0) v : ℝ) : ℂ) *
      shellSpin (F.α.ensemble i) F.sector.energy ψ h
        (Points.rearrange (Work.A01.exchangeFirst n) (Points.cons y x))
        (Fin.cons ⟨4,F.sector.energy u v⟩ q) B =
    shellSpin (F.α.ensemble i) F.sector.energy χ g x q (F.sector.turns.lie d h B) := by
  unfold shellSpin
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply integral_congr_ae
  filter_upwards with y
  by_cases hd : Analysis.D (basis u) χ y = 0
  · simp [hd]
  have hy := Work.A01.separated_of_D hx hχ hd
  have hz := Points.rearrange_in (Work.A01.exchangeFirst n) hy
  apply congrArg (fun t : ℂ => _ * t)
  exact ((F.phase.phase.flux i).rotation hz _ (hn u y hd) h d B).trans
    (exchange_central F i hy q _ _)

/-- The angular stress shells satisfy the rotation Lie algebra on each separated
phase correlation, with both orders supplied by the preceding integral formula. -/
theorem rotation_stress_shell_commutator (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ : E4 → ℝ} (hχ : Window x χ) (g h : Ortho.Skew) (B : S.Field d) :
    shellSpin (F.α.ensemble i) F.sector.energy χ g x q (F.sector.turns.lie d h B) -
    shellSpin (F.α.ensemble i) F.sector.energy χ h x q (F.sector.turns.lie d g B) =
    shellSpin (F.α.ensemble i) F.sector.energy χ (Org.bracket g h) x q B := by
  have L := F.phase.transport.spots
  have hp : Spin.Port F.sector.turns F.room.kernel.spin :=
    ⟨L.spin,L.fixes,L.group,L.signed,L.real,L.infinitesimal⟩
  have hb := (Work.A10.answer F.room.kernel.spin F.sector.turns hp).1 d g h
  have hb' := DFunLike.congr_fun hb B
  let U := phaseSlot (F.α.ensemble i) (Fin.cons ⟨d,(0 : S.Field d)⟩ q) x 0 d
  have hu (Y : S.Field d) : U Y = S.useAt (F.α.ensemble i) x (Fin.cons ⟨d,Y⟩ q) := by
    rw [show U Y = _ from phaseSlot_apply .., Fin.update_cons_zero]
  simp_rw [(F.phase.phase.flux i).rotation hx q hχ, ← hu]
  exact (U.map_sub _ _).symm.trans (congrArg U hb')

end YM.OctoberReview
#print axioms YM.OctoberReview.outer_rotation_inner_translation
#print axioms YM.OctoberReview.outer_translation_inner_rotation
#print axioms YM.OctoberReview.mixed_stress_shell_commutator

#print axioms YM.OctoberReview.nested_rotation_shells
#print axioms YM.OctoberReview.rotation_stress_shell_commutator
