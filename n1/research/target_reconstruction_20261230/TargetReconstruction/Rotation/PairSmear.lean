import TargetReconstruction.Rotation.PairBase

/-! # The energy bound on a translated one-field word -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

private def mirror : Space ≃ₗᵢ[ℝ] Space where
  toFun := flip
  invFun := flip
  left_inv x := by
    ext i
    by_cases hi : i = 3
    · simp [hi]
    simp [spatial _ hi]
  right_inv x := by
    ext i
    by_cases hi : i = 3
    · simp [hi]
    simp [spatial _ hi]
  map_add' x y := by
    ext i
    by_cases hi : i = 3
    · simp [hi,add_comm]
    simp [spatial _ hi]
  map_smul' c x := by
    ext i
    by_cases hi : i = 3
    · simp [hi]
    simp [spatial _ hi]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 3
    · simp [hi]
    simp [spatial _ hi]

private def past (h : Test) (hc : HasCompactSupport h) (a : ℝ) : Test :=
  (hc.comp_homeomorph (Homeomorph.addRight (a • axis 3))).toSchwartzMap
    ((h.smooth ⊤).comp (show ContDiff ℝ ∞ (fun x : Space => x + a • axis 3) by fun_prop))

private def adj (h : Test) (hc : HasCompactSupport h) (a : ℝ) : Test :=
  (((hc.comp_homeomorph (Homeomorph.addRight (a • axis 3))).comp_homeomorph
    mirror.toHomeomorph).comp_left (g := conjCLE) (map_zero _)).toSchwartzMap
    (conjCLE.contDiff.comp ((h.smooth ⊤).comp (show ContDiff ℝ ∞
      (fun x : Space => mirror x + a • axis 3) by fun_prop)))

private lemma ref (o : Ops V) (v : V) (h : Test) (hc : HasCompactSupport h) (a : ℝ) :
    Reflected o [(v,past h hc a)] [(o.star v,adj h hc a)] := by
  refine List.Forall₂.cons ⟨rfl,fun x => ?_⟩ List.Forall₂.nil
  change conj (h (mirror (mirror.symm x) + a • axis 3)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

def smear (o : Ops V) (G : Points V) (v : V) (h : Test) (ε : ℝ) :=
  ∫ z : Space × Space, conj (h z.1) * h z.2 *
    kernel o G v v (flip z.1 - z.2 + (2*ε) • axis 3)

private lemma val (ha : RightAngles o G) (v : V) {h : Test} (hc : HasCompactSupport h)
    {ε : ℝ} (he : 0 < ε) (hs : ∀ x ∈ tsupport h, |x 3| ≤ ε/2)
    (a b : ℝ) (hab : a+b = 2*ε) (g : Test) (hg : ∀ x, g (x - b • axis 3) = h x) :
    value G [(o.star v,adj h hc a),(v,g)] = smear o G v h ε := by
  let F (z : Space × Space) :=
    adj h hc a z.1 * g z.2 * G 2 ![z.1,z.2] ![o.star v,v]
  have first : value G [(o.star v,adj h hc a),(v,g)] = ∫ z, F z := by
    let W := [(o.star v,adj h hc a),(v,g)]
    let J (y : Fin 2 → Space) := (∏ i : Fin 2, (W.get i).2 (y i)) *
        G 2 y (fun i => (W.get i).1)
    change (∫ y, J y) = _
    rw [← (volume_preserving_finTwoArrow Space).symm _ |>.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e : MeasurableEquiv.finTwoArrow.symm z = ![z.1,z.2] := by
      funext i; fin_cases i <;> rfl
    change J (MeasurableEquiv.finTwoArrow.symm z) = F z
    rw [e]
    unfold J
    rw [Fin.prod_univ_two,show (fun i : Fin 2 => (W.get i).1) = ![o.star v,v] by
      funext i; fin_cases i <;> rfl]
    rfl
  let R := mirror.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl Space)
  have pr : MeasurePreserving R (volume : Measure (Space × Space)) volume :=
    mirror.measurePreserving.prod (MeasurePreserving.id _)
  let D := (MeasurableEquiv.addRight (-(a • axis 3))).prodCongr
    (MeasurableEquiv.addRight (-(b • axis 3)))
  have pd : MeasurePreserving D (volume : Measure (Space × Space)) volume :=
    (measurePreserving_add_right volume _).prod (measurePreserving_add_right volume _)
  rw [first, ← pr.integral_comp' F, ← pd.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let x := flip (z.1 - a • axis 3)
  let y := z.2 - b • axis 3
  change adj h hc a x * g y * G 2 ![x,y] ![o.star v,v] = _
  have eq : adj h hc a x = conj (h z.1) := by
    change conj (h (mirror (mirror.symm (z.1 - a • axis 3)) + a • axis 3)) = _
    rw [LinearIsometryEquiv.apply_symm_apply,sub_add_cancel]
  rw [eq, show g y = _ from hg z.2]
  by_cases h1 : h z.1 = 0
  · simp [h1]
  by_cases h2 : h z.2 = 0
  · simp [h2]
  have dif : x-y = flip z.1 - z.2 + (2*ε) • axis 3 := by
    ext i
    by_cases hi : i = 3
    · simp [x,y,hi]; linarith
    simp [x,y,spatial _ hi,ax' _ hi]
  have ne : x ≠ y := by
    have t := (abs_le.mp (hs z.1 (subset_tsupport _ h1))).2
    have u := (abs_le.mp (hs z.2 (subset_tsupport _ h2))).2
    intro e
    have w := congrArg (fun z : Space => z 3) e
    simp [x,y] at w
    linarith
  rw [shift ha _ _ ne, dif]; rfl

private lemma empty (ha : RightAngles o G) : value G [] = 1 := by
  unfold value
  simp [ha.empty, Measure.real, MeasureTheory.volume_pi]

lemma energy (ha : RightAngles o G) (v : V) :
    ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
    ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 3| ≤ ε/2) →
      ‖smear o G v h ε‖ ≤ (C / ε^N * (s.sup (schwartzSeminormFamily ℂ Space ℂ)) h)^2 := by
  obtain ⟨N,C,s,hb⟩ := ha.bound v
  refine ⟨N,|C|,s,abs_nonneg _,?_⟩
  intro ε he he' h hc hs
  let w := [(v,past h hc ε)]
  let r := [(o.star v,adj h hc ε)]
  let e := [(o.star v,adj h hc (2*ε))]
  have hw : Past w := by
    have c : HasCompactSupport (past h hc ε) := hc.comp_homeomorph (Homeomorph.addRight _)
    refine ⟨by simp [w,Decreasing,c],?_⟩
    intro z hz x hx
    obtain rfl := List.mem_singleton.mp hz
    have t := hs (x + ε • axis 3) (tsupport_comp_subset_preimage h
      (f := fun x : Space => x + ε • axis 3) (by fun_prop) hx)
    simp at t
    linarith [(abs_le.mp t).2]
  have hl : Earlier ε w [(v,past h hc (2*ε))] := by
    refine List.Forall₂.cons ⟨rfl,fun x => ?_⟩ List.Forall₂.nil
    change h (x - ε • axis 3 + (2*ε) • axis 3) = h (x + ε • axis 3)
    congr 1; module
  have b := hb ε he he' h hc hs 1 1 (fun _ => 1) (fun _ => 1)
    (fun _ => w) (fun _ => r) (fun _ => e) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ => ⟨hw,ref _ _ _ _ _,_,hl,ref _ _ _ _ _⟩)
    (fun _ => ⟨by simp [Past, Decreasing],List.Forall₂.nil,List.Forall₂.nil⟩)
  have a := val ha v hc he hs (2*ε) 0 (by ring) h (by simp)
  have d := val ha v hc he hs ε ε (by ring) (past h hc ε) (fun x => by
    change h (x - ε • axis 3 + ε • axis 3) = _; rw [sub_add_cancel])
  simp only [form,Fin.sum_univ_one,map_one,one_mul,w,r,e,List.nil_append,List.cons_append,
    empty ha,a,d,one_re,Real.sqrt_one,mul_one] at b
  let X := smear o G v h ε
  have u : ‖X‖ ≤ |C| / ε^N * (s.sup (schwartzSeminormFamily ℂ Space ℂ)) h * Real.sqrt ‖X‖ := by
    apply b.trans
    have p := apply_nonneg ((s.sup (schwartzSeminormFamily ℂ Space ℂ))) h
    exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_abs_self C) (by positivity)) p) (Real.sqrt_le_sqrt (re_le_norm X))
      (by positivity) (by positivity)
  by_cases n : ‖X‖ = 0
  · exact n.le.trans (sq_nonneg _)
  have q := Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg X) (Ne.symm n))
  have p : Real.sqrt ‖X‖ ≤ |C| / ε^N * (s.sup (schwartzSeminormFamily ℂ Space ℂ)) h := by
    apply le_of_mul_le_mul_right _ q
    rwa [← sq,Real.sq_sqrt (norm_nonneg _)]
  exact (Real.sq_sqrt (norm_nonneg X)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) p 2)

end
end TargetReconstruction.Rotation.Pair
