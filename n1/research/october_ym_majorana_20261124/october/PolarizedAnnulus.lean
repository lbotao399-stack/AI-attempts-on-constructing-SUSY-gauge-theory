-- SPDX-License-Identifier: Apache-2.0
import YM.AnalyticNext.CONNECTED_ACTIVITY_JETS_E6.Annulus

set_option autoImplicit false
noncomputable section
namespace YM.ConnectedActivityE6.OctoberReview
open Filter Function Lattice RG Pressure Pressure.Stores Pressure.Tube Tree Wilson Finset MeasureTheory
open Push Push.AbsoluteSums Precision Exterior Shell Channel Next.Fluctuations SectorMeasure Oriented Work.E03
open Bloch Laurent SliceRows Tags Packets
open Coat
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius ContDiff BigOperators Classical
variable {G : Gauge}

private theorem square_defect (b v : G.Color) :
    ‖b‖^2/2 - (‖v‖^2/2 + inner ℝ v (b-v)) = ‖b-v‖^2/2 := by
  have he := norm_add_sq_real v (b-v)
  rw [show v + (b-v) = b by abel] at he
  linarith

/-- The measured stroke minus its affine reply is second order. Removing
    the signed mixed term leaves a nonnegative fourth-order energy, with
    one price before the finite sides, fields and rows. -/
theorem polarized_soft_bills (P : Teller G) (L : Side) (D : Patch)
    (hD : D.Branches P.bind G) {w : ℝ → ℝ} (h : Rate G L (-(1/2)) w)
    (hp : ∀ᶠ x in atTop, 0 ≤ w x) :
    ∃ F : ℝ → ℝ, Rate G L (-2) F ∧ ∀ᶠ x : ℝ in atTop,
      0 ≤ F x ∧ ∀ (c f : Side) (S : StepData c f) (T : Tube G S),
      S.patch = D → S.patch.L = L → Room P S T x →
      ∀ (U : Config G f) (k : S.Choices) (V : Config G c) (p : Site c) (u : Directions G f),
        Clean V x p (radiusB x) → Grafted V U u p (radiusB x / 2) (w x) S →
        let affine (i : Rod c f) := ‖reply T x V k u i‖^2/2 +
          inner ℝ (reply T x V k u i) (bill T x U k V i - reply T x V k u i)
        (∀ b : Cell f, S.ratio.parent b.1 = p →
          soft T x U V k b - (∑ i : Bool, affine (.inl (b,i))) ∈ Set.Icc 0 (F x)) ∧
        ∀ b : Bond c, b.1 = p → softI T x U V k b - affine (.inr b) ∈ Set.Icc 0 (F x) := by
  obtain ⟨J, δ, hJ, hd, hw⟩ := Work.E05.curvature_lower G
  obtain ⟨M, E, hM, hE, H⟩ := strokes P L D hD h hp
  let a := P.top.clip.direct
  let b := P.bind.penalty
  let X v x := v*(J/2)*(2/Real.sqrt v*M x)^4
  let F x := X a x + X b x + (E x)^2
  have hX (v : ℝ) : Rate G L (-2) (X v) := by
    convert ((hM.mul_left (2/Real.sqrt v)).pow 4).mul_left (v*(J/2)) using 1
    norm_num
  have hE2 : Rate G L (-2) (fun x => (E x)^2) := by
    convert hE.pow 2 using 1
    norm_num
  refine ⟨F, ((hX a).add (hX b)).add hE2, ?_⟩
  filter_upwards [H, marks_here P L D hD h hp δ hd] with x hx he
  obtain ⟨hy, hz, H⟩ := hx
  have ha : 0 < a := P.top.clip.quadratic_pos
  have hb : 0 < b := P.bind.penalty_pos
  have hXa : 0 ≤ X a x := by unfold X; positivity
  have hXb : 0 ≤ X b x := by unfold X; positivity
  refine ⟨by dsimp [F]; positivity, ?_⟩
  intro c f S T hS hL hR U k V p u hc hu affine
  obtain ⟨_, hdir, hfine⟩ := he c f S T hS hL hR U k V p u hc hu
  have ht i (hi : focus S i = p) :
      ‖entryCost T (till x) U k V i‖ ≤ M x ∧
      ‖bill T x U k V i‖^2/2 - affine i ∈ Set.Icc 0 ((E x)^2/2) := by
    obtain ⟨hB, hErr⟩ := H c f S T hS hL hR U k V i u (hi.symm ▸ hc) (hi.symm ▸ hu)
    refine ⟨hB, ?_⟩
    change ‖_‖^2/2 - (‖_‖^2/2 + inner ℝ _ (_-_)) ∈ _
    rw [square_defect]
    exact ⟨by positivity, div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (accuracy2 i hErr) 2) (by norm_num)⟩
  have h₁ : T.high.direct = a := by rw [hR.accepted.high]
  have h₂ : S.kernel.penalty = b := by rw [hR.accepted.knobs]
  constructor
  · intro i hi
    have hv := hw _ (hfine i hi.symm)
    have ht0 : ‖Real.sqrt T.high.direct • G.curvature (faceValue U i)‖ ≤ M x := (ht (.inl (i,false)) hi).1
    rw [h₁] at ht0
    have hupp := mul_le_mul_of_nonneg_left (flaw_bound hJ.le hv.1 (sqrt_compare ha hy _ hv.2 ht0)) ha.le
    rw [abs_of_nonneg (flaw_nonneg _)] at hupp
    have hlow := mul_nonneg ha.le (flaw_nonneg (faceValue U i))
    have htrue := (ht (.inl (i,true)) hi).2
    have hfalse := (ht (.inl (i,false)) hi).2
    rw [soft, h₁, add_sub_assoc, ← Finset.sum_sub_distrib, Fintype.sum_bool]
    change _ ≤ _ ∧ _ ≤ _
    dsimp [F, X] at *
    exact ⟨by linarith [htrue.1,hfalse.1], by linarith [htrue.2,hfalse.2]⟩
  · rintro ⟨q,i⟩ hq
    change q = p at hq
    subst q
    let j := (p,i)
    let v := V j * (S.prediction U k j)⁻¹
    have hv := hw v (hdir i).2
    have ht0 : ‖Real.sqrt S.kernel.penalty • G.curvature v‖ ≤ M x := (ht (.inr j) rfl).1
    rw [h₂] at ht0
    have hupp := mul_le_mul_of_nonneg_left (flaw_bound hJ.le hv.1 (sqrt_compare hb hy _ hv.2 ht0)) hb.le
    rw [abs_of_nonneg (flaw_nonneg _)] at hupp
    have hlow := mul_nonneg hb.le (flaw_nonneg v)
    have hnoise := (ht (.inr j) rfl).2
    rw [softI, h₂]
    change b*flaw v + ‖bill T x U k V (.inr j)‖^2/2 - affine (.inr j) ∈ _
    rw [add_sub_assoc]
    change _ ≤ _ ∧ _ ≤ _
    dsimp [F, X] at *
    exact ⟨by linarith [hnoise.1], by linarith [hnoise.2, sq_nonneg (E x)]⟩

/-- The same price works for every actual debit on the physical annulus,
    with the stronger absolute bound at selected rows. -/
theorem selected_debit_annulus (P : Teller G) (L : Side) (D : Patch) (hd : D.Branches P.bind G)
    (A : ℝ) (hA : 0 < A) {w : ℝ → ℝ} (h : Rate G L (-(1/2)) w)
    (hp : ∀ᶠ x in atTop, 0 ≤ w x) :
    ∃ E : ℝ → ℝ, Rate G L (-(3/2)) E ∧ ∀ᶠ x in atTop,
      0 ≤ E x ∧ ∀ (c f : Side) (S : StepData c f) (T : Tube G S) (F : Forest S.ratio)
      (X : Coat T F), X.x = x → S.patch = D → S.patch.L = L → Room P S T x →
      ∀ (Z : Stores S) (u : Directions G f) (p : Spot c f) (s : Signed) (W γ : ℝ),
      Bid.Maximum A T x (pull s 0 X.V) → ShellAccess S G X.x W X.width γ →
      γ*(2*(X.width*X.t)) ≤ w x → Coat.Controlled X (304*X.B) Z u (w x) →
      Tags.Wide Z (300*X.B) (X.input u) X.k X.V X.x W →
      Inside (X.addr s p) Z (200*X.B) → ¬ Inside (X.addr s p) Z (2*X.B) →
      -E x ≤ X.debit u s p ∧ (X.selected s p → |X.debit u s p| ≤ E x) := by
  obtain ⟨E, e, H⟩ := Coat.light_costs P L D hd A hA h hp
  refine ⟨E, e, H.mono ?_⟩
  intro x h
  refine ⟨h.1, ?_⟩
  intro c f S T F X hx hS hL hR Z u p s W γ hm hr hg hu hc hi hf
  subst x
  have hclean : Clean X.V X.x (X.addr s p) X.B :=
    clean_halo Z hc (clear hf (by rw [separation_self]; omega)) hi (by omega)
  have hb := X.fosters hr s p u (X.addr s p) rfl hi hf hc hu hg
  rw [X.turn_debit hR s u p hc hi hf]
  exact h.2 c f S T F X rfl hS hL hR u p s hclean hb hm

/-- On a selected annular fine plaquette or noise bond, subtracting exactly
    the measured signed mixed term from its actual debit leaves a nonnegative
    rate-minus-two remainder. Unselected fine and noise debits are nonnegative. -/
theorem polarized_debit_annulus (P : Teller G) (L : Side) (D : Patch) (hd : D.Branches P.bind G)
    {w : ℝ → ℝ} (h : Rate G L (-(1/2)) w) (hp : ∀ᶠ x in atTop, 0 ≤ w x) :
    ∃ E : ℝ → ℝ, Rate G L (-2) E ∧ ∀ᶠ x in atTop,
      0 ≤ E x ∧ ∀ (c f : Side) (S : StepData c f) (T : Tube G S) (F : Forest S.ratio)
      (X : Coat T F), X.x = x → S.patch = D → S.patch.L = L → Room P S T x →
      ∀ (Z : Stores S) (u : Directions G f) (r : Rod c f) (s : Signed) (W γ : ℝ),
      ShellAccess S G X.x W X.width γ → γ*(2*(X.width*X.t)) ≤ w x →
      Controlled X (304*X.B) Z u (w x) → Tags.Wide Z (300*X.B) (X.input u) X.k X.V X.x W →
      let p := spot S r
      Inside (X.addr s p) Z (200*X.B) → ¬ Inside (X.addr s p) Z (2*X.B) →
      let mixed (q : Rod c f) := inner ℝ (X.realPath s q u)
        (bill T X.x (pull s 0 (X.input u)) (choice s X.k) (pull s 0 X.V) q - X.realPath s q u)
      (if X.selected s p then X.debit u s p - (∑ q ∈ parents p, mixed q) ∈ Set.Icc 0 (E x)
        else 0 ≤ X.debit u s p) := by
  obtain ⟨E, e, H⟩ := polarized_soft_bills P L D hd h hp
  refine ⟨E, e, H.mono ?_⟩
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro c f S T F X hX hS hL hR Z u r s W γ hShell hγ hU hW p hi ho mixed
  subst x
  have hClean : Clean X.V X.x (X.addr s p) X.B :=
    clean_halo Z hW (clear ho (by rw [separation_self]; omega)) hi (by omega)
  have hGraft := X.fosters hShell s p u (X.addr s p) rfl hi ho hW hU hγ
  let V := pull s 0 X.V
  let U := pull s 0 (X.input u)
  let k := choice s X.k
  let v := displacement s (X.signal u) (replica S.ratio X.V)
  have hC : Clean V X.x (lead S p) X.B := hClean.turn
  have hB : 100 ≤ X.B := hR.sight.1
  have hG : Grafted V U v (lead S p) (X.B/2) (w X.x) S :=
    (hGraft.less (i := X.addr s p) (d := X.B/2+1) (by rw [separation_self, zero_add]; omega)).in_channel ..
  have hrows := hx.2 c f S T hS hL hR U k V (lead S p) v hC hG
  rw [X.turn_debit hR s u p hW hi ho]
  by_cases hs : X.selected s p
  · rw [if_pos hs]
    rcases r with ⟨b,t⟩ | b
    · change X.light u s (.inl b) - _ ∈ _
      rw [Coat.light, X.reply_spotF s b hs u]
      have hsum : (∑ q ∈ parents (.inl b), mixed q) = ∑ i : Bool, mixed (.inl (b,i)) := by
        simp [parents]
      change soft T X.x U V k b - _ - (∑ q ∈ parents (.inl b), mixed q) ∈ _
      rw [hsum, sub_sub, ← Finset.sum_add_distrib]
      exact hrows.1 b rfl
    · change X.light u s (.inr (.inl b)) - _ ∈ _
      rw [Coat.light, X.reply_spotI s b hs u]
      change principal T X.x U V (S.prediction U k) (.inr (.inl b)) - _ -
        (∑ q ∈ parents (.inr (.inl b)), mixed q) ∈ _
      rw [show principal T X.x U V (S.prediction U k) (.inr (.inl b)) = softI T X.x U V k b from
        splitI T X.x U V k b, sub_sub]
      rw [parents, Finset.sum_singleton]
      exact hrows.2 b rfl
  · rw [if_neg hs, Coat.light, X.uncaptured u s p hs, sub_zero]
    rcases r with ⟨b,t⟩ | b
    · exact X.frozen_positive b s u
    · exact X.noise_positive b s u

end YM.ConnectedActivityE6.OctoberReview

#print axioms YM.ConnectedActivityE6.OctoberReview.polarized_soft_bills
#print axioms YM.ConnectedActivityE6.OctoberReview.selected_debit_annulus

#print axioms YM.ConnectedActivityE6.OctoberReview.polarized_debit_annulus
