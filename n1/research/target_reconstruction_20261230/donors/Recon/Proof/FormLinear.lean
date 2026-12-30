import Recon.Proof.OneField
import Recon.Proof.WordBounded
import Recon.Stmt.Forms

/-! # The nodes `FormLinear` and `FormNull`, from the density of a word -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

-- In the original namespace this name denoted the label type.
local notation "LatticeGap.Label" => Label

namespace Recon

namespace Label


open WordSpaceForm One

/-- The labels and functions before, at and after one position. -/
theorem split₂ (l m : Wd Label) : ∃ (n : ℕ) (i : Fin n) (V' : Fin n → LatticeGap.Label) (f : Fin n → Test),
    ∀ V h, l ++ (V, h) :: m = word (Function.update V' i V) (Function.update f i h) := by
  let V1 : Fin l.length → LatticeGap.Label := fun j => (l.get j).1
  let V2 : Fin m.length → LatticeGap.Label := fun j => (m.get j).1
  refine ⟨l.length + (m.length + 1), Fin.natAdd _ 0, Fin.append V1 (Fin.cons 0 V2),
    Fin.append (fun j => (l.get j).2) (Fin.cons 0 fun j => (m.get j).2), fun V h => ?_⟩
  have a : l = word V1 fun j => (l.get j).2 := by simp [word, V1]
  have b : m = word V2 fun j => (m.get j).2 := by simp [word, V2]
  have c : (V, h) :: m = word (Fin.cons V V2) (Fin.cons h fun j => (m.get j).2) := by
    conv_lhs => rw [b]
    simp [word, List.ofFn_succ]
  conv_lhs => rw [c, a]
  rw [word, word, word, ← List.ofFn_fin_append]
  congr 1; funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have : Fin.castAdd (m.length + 1) i ≠ Fin.natAdd l.length 0 := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne this]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have : Fin.natAdd l.length i.succ ≠ Fin.natAdd l.length 0 := fun e => by
        have := congrArg Fin.val e; simp at this
      simp [Function.update_of_ne this]

/-- The labels before, at and after one position. -/
theorem split (l m : Wd Label) (h : Test) : ∃ (n : ℕ) (i : Fin n) (V' : Fin n → LatticeGap.Label) (f : Fin n → Test),
    ∀ V, l ++ (V, h) :: m = word (Function.update V' i V) f := by
  obtain ⟨n, i, V', f, e⟩ := split₂ l m
  exact ⟨n, i, V', Function.update f i h, fun V => e V h⟩

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

/-- The value of an ordered word is linear in each label. -/
theorem val_linear (ax : Axioms S G o) {l m : Wd Label} {h : Test} (a : ℂ) (V W : LatticeGap.Label) (O : Ordered (l ++ (V, h) :: m)) :
    val S (l ++ (a • V + W, h) :: m) = a * val S (l ++ (V, h) :: m) + val S (l ++ (W, h) :: m) := by
  obtain ⟨n, i, V', f, e⟩ := split l m h
  rw [e] at O
  have t := timeOrdered_word O
  rw [e, e, e, val_word, val_word, val_word, ax.points.kernel _ _ _ t, ax.points.kernel _ _ _ t, ax.points.kernel _ _ _ t]
  have int (V) : Integrable fun x => G _ x V * ∏ j, f j (x j) := by
    have := integrable (ax.points.smooth _ V).continuousOn f t.1 fun x hx =>
      later_inj fun i j ij => t.2 i j ij _ (hx i trivial) _ (hx j trivial)
    simpa only [smul_eq_mul, mul_comm] using this
  rw [← integral_const_mul, ← integral_add ((int _).const_mul a) (int _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [MultilinearMap.map_update_add, MultilinearMap.map_update_smul, smul_eq_mul]
  ring

/-- An ordered word with a null label is zero. -/
theorem val_null (ax : Axioms S G o) {l m : Wd Label} {h : Test} {V : LatticeGap.Label} (n : V ∈ null G) (O : Ordered (l ++ (V, h) :: m)) :
    val S (l ++ (V, h) :: m) = 0 := by
  obtain ⟨_, i, V', f, e⟩ := split l m h
  rw [e] at O
  have t := timeOrdered_word O
  rw [e, val_word, ax.points.kernel _ _ _ t]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : ∀ j, x j ∈ tsupport (f j)
  · simp only [n _ i V' x (later_inj fun i j ij => t.2 i j ij _ (hx i) _ (hx j)), zero_mul, Pi.zero_apply]
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    have : ∏ j, f j (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (f := f j) hj)
    simp only [this, mul_zero, Pi.zero_apply]

/-- The words `F' ++ (V, h) :: L₁` of the nodes are ordered. -/
theorem slab_ordered {ε : ℝ} (ε0 : 0 < ε) {F F₁ F' L L₁ : Wd Label} (pF : Positive F) (mF : Moved (ε • e0) F F₁) (rF : Reflected o F₁ F')
    (pL : Positive L) (mL : Moved (ε • e0) L L₁) (V : LatticeGap.Label) {h : Test} (c : HasCompactSupport h) (s : ∀ x ∈ tsupport h, |x 0| < ε) :
    Ordered (F' ++ (V, h) :: L₁) := by
  have late {F F₁ : Wd Label} (p : Positive F) (m : Moved (ε • e0) F F₁) : Ordered F₁ ∧ ∀ q ∈ F₁, ∀ x ∈ tsupport q.2, ε < x 0 := by
    rw [Late.moved_eq m]
    refine ⟨Near.shw_ordered p.1, fun q hq x hx => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    have := p.2 r hr _ (Near.sh_support hx)
    simpa [e0] using this
  have hF := late pF mF
  have hL := late pL mL
  have oF := ordered_append o (F := F₁) (K := L₁) ⟨hF.1, fun q hq x hx => ε0.trans (hF.2 q hq x hx)⟩ ⟨hL.1, fun q hq x hx => ε0.trans (hL.2 q hq x hx)⟩
  rw [← reflected_eq rF] at oF
  obtain ⟨a, b, d⟩ := List.pairwise_append.1 oF.2
  refine ⟨fun q hq => ?_, List.pairwise_append.2 ⟨a, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, b⟩, fun p hp q hq x hx y hy => ?_⟩⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact oF.1 q (List.mem_append_left _ hq)
    obtain rfl | hq := List.mem_cons.1 hq
    · exact c
    · exact oF.1 q (List.mem_append_right _ hq)
  · exact (lt_of_abs_lt (s x hx)).trans (hL.2 q hq y hy)
  · obtain rfl | hq := List.mem_cons.1 hq
    · rw [reflected_eq rF, rw', List.mem_reverse, List.mem_map] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      have := hF.2 r hr _ (refl_support _ x hx)
      simp [FieldNodes.flip, e0] at this
      have := neg_lt_of_abs_lt (s y hy)
      linarith
    · exact d p hp q hq x hx y hy

/-- A density that is continuous near time zero has integrable products with the test functions there. -/
theorem _root_.Recon.slab_integrable {ε : ℝ} {w : E4 → ℂ} (cw : ContinuousOn w {x | |x 0| < ε}) {h : Test} (c : HasCompactSupport h)
    (s : ∀ x ∈ tsupport h, |x 0| < ε) : Integrable fun x => h x * w x := by
  have s' : Function.support (fun x => h x * w x) ⊆ tsupport h := fun x hx => by
    by_contra n; exact hx (by simp [image_eq_zero_of_notMem_tsupport n])
  rw [← integrableOn_iff_integrable_of_support_subset s']
  exact (h.continuous.continuousOn.mul (cw.mono s)).integrableOn_compact c

/-- A bounded operator is determined by its values between words at positive times. -/
theorem ext_words {K : Space S o} {A B : K.H →L[ℂ] K.H}
    (h : ∀ F L, Positive F → Positive L → ⟪K.cls F, A (K.cls L)⟫_ℂ = ⟪K.cls F, B (K.cls L)⟫_ℂ) : A = B := by
  refine ContinuousLinearMap.ext_on K.dense ?_
  rintro _ ⟨L, pL, rfl⟩
  refine K.dense.eq_of_inner_right (𝕜 := ℂ) fun v hv => ?_
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨F, pF, rfl⟩ := hx; exact h F L pF pL
  | zero => simp
  | add x y _ _ hx hy => simpa [inner_add_left] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx => simpa [inner_smul_left] using Or.inl hx

end Label

theorem formLinear (hD : WordDensity Label) (hA : FormAtWords Label) : FormLinear Label := by
  intro S G o ax K U ac sp κ hκ a V W P Q R pP pQ pR rP rQ rR ε hε
  refine Recon.Label.ext_words fun F L pF pL => ?_
  have e : 2 * (ε / 2) = ε := by ring
  have h2 : 0 < ε / 2 := by linarith
  have mF := Near.shw_moved (ε • e0) F
  have mL := Near.shw_moved (ε • e0) L
  have mF' : Moved ((2 * (ε / 2)) • e0) F (Near.shw (ε • e0) F) := by rw [e]; exact mF
  have mL' : Moved ((2 * (ε / 2)) • e0) L (Near.shw (ε • e0) L) := by rw [e]; exact mL
  have rF := WordSpaceForm.reflected o (Near.shw (ε • e0) F)
  have small {x : E4} (h : |x 0| < ε / 2) : |x 0| < ε := by linarith
  obtain ⟨v, cv, hv⟩ := hD S G o ax V ε hε F _ _ L _ pF mF rF pL mL
  obtain ⟨w, cw, hw⟩ := hD S G o ax W ε hε F _ _ L _ pF mF rF pL mL
  have cv' := cv.continuousOn.mono fun x (h : |x 0| < ε / 2) => small h
  have cw' := cw.continuousOn.mono fun x (h : |x 0| < ε / 2) => small h
  have at0 {V P} (pP : PointForm U κ P) (rP : Represents K U κ V P) := hA S G o ax K U ac sp κ hκ V P pP rP (ε / 2) h2 F _ _ L _ pF mF' rF pL mL'
  have eP := (at0 pP rP v cv' fun h c s => hv h c fun x hx => small (s x hx)).2
  have eQ := (at0 pQ rQ w cw' fun h c s => hw h c fun x hx => small (s x hx)).2
  have eR := (at0 pR rR (fun x => a * v x + w x) ((continuousOn_const.mul cv').add cw') fun h c s => by
    have s' := fun x hx => small (s x hx)
    rw [Recon.Label.val_linear ax a V W (Recon.Label.slab_ordered hε pF mF rF pL mL V c s'), hv h c s', hw h c s', ← integral_const_mul, ← integral_add]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · exact (slab_integrable cv' c s).const_mul a
    · exact slab_integrable cw' c s).2
  rw [e] at eP eQ eR
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right, ← eP, ← eQ, ← eR]

theorem formNull (hA : FormAtWords Label) : FormNull Label := by
  intro S G o ax K U ac sp κ hκ V hV P pP rP ε hε
  refine Recon.Label.ext_words fun F L pF pL => ?_
  have e : 2 * (ε / 2) = ε := by ring
  have h2 : 0 < ε / 2 := by linarith
  have mF := Near.shw_moved (ε • e0) F
  have mL := Near.shw_moved (ε • e0) L
  have mF' : Moved ((2 * (ε / 2)) • e0) F (Near.shw (ε • e0) F) := by rw [e]; exact mF
  have mL' : Moved ((2 * (ε / 2)) • e0) L (Near.shw (ε • e0) L) := by rw [e]; exact mL
  have rF := WordSpaceForm.reflected o (Near.shw (ε • e0) F)
  have := (hA S G o ax K U ac sp κ hκ V P pP rP (ε / 2) h2 F _ _ L _ pF mF' rF pL mL' (fun _ => 0) continuousOn_const fun h c s => by
    rw [Recon.Label.val_null ax hV (Recon.Label.slab_ordered hε pF mF rF pL mL V c fun x hx => (s x hx).trans (by linarith))]; simp).2
  rw [e] at this
  simpa using this.symm

end Recon
