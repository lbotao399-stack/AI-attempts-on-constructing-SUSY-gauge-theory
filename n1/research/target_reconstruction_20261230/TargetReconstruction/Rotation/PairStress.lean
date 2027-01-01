import TargetReconstruction.Rotation.PairTensor

/-! # Subtraction of the limiting stress correlation -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

variable {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V}
  {n : Fin 4 → Fin 4 → V → ℂ}

private lemma starEq (hl : StressLaws o G T S n) (i j : Fin 4) (v : V) {x : Space} (hx : x ≠ 0) :
    kernel o G (T i j) v x = tensorSign i j * G 2 ![x,0] ![T i j,v] := by
  rw [kernel, ln (hl.star i j) hx]
  exact (left G x v).map_smul (tensorSign i j) _

private lemma sign (i j : Fin 4) : tensorSign i j = 1 ∨ tensorSign i j = -1 := by
  unfold tensorSign; split_ifs <;> simp

private lemma rawLimit (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (hl : StressLaws o G T S n) (i j k l : Fin 4) : ∃ z, Limit (raw G T i j k l) z := by
  obtain ⟨z,hz⟩ := crossLimit h ha hc (T i j) (T k l)
  refine ⟨tensorSign i j * z, fun p hp => ((hz p hp).const_mul _).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [starEq hl _ _ _ (nz (by rwa [hp]))]
  rcases sign i j with d | d <;> simp [d,raw]

private lemma expanded (hl : StressLaws o G T S n) (c : Fin 4 → Fin 4 → ℂ)
    {x : Space} (hx : x ≠ 0) :
    kernel o G (∑ i, ∑ j, c i j • T i j) (∑ i, ∑ j, c i j • T i j) x =
      ∑ i, ∑ j, ∑ k, ∑ l, conj (c i j) * c k l * tensorSign i j * raw G T i j k l x := by
  change left G x _ (o.star _) = _
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change _ * right G x _ (∑ k, ∑ l, c k l • T k l) = _
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  change _ * (_ * kernel o G (T i j) (T k l) x) = _
  rw [starEq hl _ _ _ hx]
  simp only [raw, mul_assoc]

private lemma conservation (hl : StressLaws o G T S n) (j k l : Fin 4) {x : Space}
    (hx : x ≠ 0) : ∑ i, deriv (fun t : ℝ => raw G T i j k l (x + t • axis i)) 0 = 0 := by
  have e (y : Space) : Function.update ![x,0] 0 y = ![y,0] := by
    funext i; fin_cases i <;> simp
  have g (u : V) : Function.update ![0,T k l] 0 u = ![u,T k l] := by
    funext i; fin_cases i <;> simp
  simpa only [raw,axis,e,g,cons_val_zero] using hl.conserved j 2 0 ![0,T k l] _ (inj hx)

private lemma growth (hg : PairGrowth) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (hl : StressLaws o G T S n) (i j : Fin 4) (a : ℂ) :
    ∃ (M : ℕ) (C : ℝ), ∀ t, 0 < t → t ≤ 1 →
      ‖raw G T i j i j (t • axis 3) - a‖ ≤ C / t^M := by
  obtain ⟨M,C,h⟩ := hg V o G ha hc (T i j)
  refine ⟨M,C+‖a‖,fun t ht ht' => ?_⟩
  rw [add_div]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · have d : ‖kernel o G (T i j) (T i j) (t • axis 3)‖ ≤ _ := h t ht ht'
    rw [starEq hl _ _ _ (nz (by rwa [ax])), norm_mul] at d
    rcases sign i j with e | e <;> simpa [e] using d
  · exact (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht'))

lemma stress (h : PointSpectral) (hg : PairGrowth) : StressIsPair := by
  intro V _ _ o G T S n ha hc hl
  choose a ha' using rawLimit h ha hc hl
  have uniq {f g : Space → ℂ} {u v : ℂ} (hu : Limit f u) (hv : Limit g v)
      (e : ∀ x, x ≠ 0 → f x = g x) : u = v := by
    apply hu.unique
    intro p hp
    apply (hv p hp).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (e _ (nz (by rwa [hp]))).symm
  refine ⟨a, ?_⟩
  constructor
  · intro i j k l
    have d : ContDiff ℝ ∞ (fun x : Space => ![x, (0 : Space)]) := by
      apply contDiff_pi.mpr
      intro r; fin_cases r <;> simp <;> fun_prop
    exact ((ha.smooth 2 ![T i j,T k l]).comp d.contDiffOn (fun _ hx => inj hx)).sub
      contDiffOn_const
  · intro i j k l x hx
    exact congrArg₂ (· - ·) (ln (hl.symmetric i j) hx _)
      (uniq (ha' i j k l) (ha' j i k l) fun _ hy => ln (hl.symmetric i j) hy _)
  · intro i j k l x hx
    exact congrArg₂ (· - ·) (rn (hl.symmetric k l) hx _)
      (uniq (ha' i j k l) (ha' i j l k) fun _ hy => rn (hl.symmetric k l) hy _)
  · intro i j k l x hx
    exact congrArg₂ (· - ·) (exchange ha hl i j k l hx)
      (uniq (ha' i j k l) (ha' k l i j) fun _ hy =>
        (exchange ha hl i j k l hy).trans (invert ha hl k l i j hy).symm)
  · intro j k l x hx
    simp only [deriv_sub_const]
    exact conservation hl j k l hx
  · intro u v huv i j k l x hx
    simp only [mul_sub,Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) (turn ha hl huv i j k l hx (moved_ne huv hx)) ?_
    obtain ⟨p,hp,hq⟩ := ray huv
    let R := quarterTurn u v
    let q (t : ℝ) := moved R (p t)
    refine tendsto_nhds_unique (ha' i j k l p hp) (Tendsto.congr'
      (f₁ := fun t => ∑ i', ∑ j', ∑ k', ∑ l',
        ((R i' i * R j' j * R k' k * R l' l : ℝ) : ℂ) * raw G T i' j' k' l' (q t)) ?_ ?_)
    · exact Eventually.mono (eventually_gt_atTop 0) fun t ht =>
        (turn ha hl huv i j k l (x := p t) (nz (by rwa [hp])) (nz (by rwa [hq]))).symm
    · apply tendsto_finsetSum; intro i' _
      apply tendsto_finsetSum; intro j' _
      apply tendsto_finsetSum; intro k' _
      apply tendsto_finsetSum; intro l' _
      exact (ha' i' j' k' l' q hq).const_mul _
  · intro c s hs
    let w := ∑ i, ∑ j, c i j • T i j
    obtain ⟨z,hz,m,hm,hsup,he⟩ := splitAtom (single h ha hc w hs)
    have d : z = ∑ i, ∑ j, ∑ k, ∑ l, conj (c i j) * c k l * tensorSign i j * a i j k l := by
      refine tendsto_nhds_unique (hz _ ax) (Tendsto.congr'
        (f₁ := fun t => ∑ i, ∑ j, ∑ k, ∑ l,
          conj (c i j) * c k l * tensorSign i j * raw G T i j k l (t • axis 3)) ?_ ?_)
      · exact Eventually.mono (eventually_gt_atTop 0) fun t ht =>
          (expanded hl c (x := t • axis 3) (nz (by rwa [ax]))).symm
      · apply tendsto_finsetSum; intro i _
        apply tendsto_finsetSum; intro j _
        apply tendsto_finsetSum; intro k _
        apply tendsto_finsetSum; intro l _
        exact (ha' i j k l _ ax).const_mul _
    refine ⟨m,hm,hsup,fun x hx => ?_⟩
    rw [← he x hx, d]
    change _ = kernel o G w w x - _
    rw [show kernel o G w w x = _ from expanded hl c (nz (hs.trans_le hx))]
    simp only [mul_sub,Finset.sum_sub_distrib,raw]
  · exact fun i j => growth hg ha hc hl i j _
  · intro i j k l
    simpa using (ha' i j k l _ ax).sub_const (a i j k l)

end
end TargetReconstruction.Rotation.Pair
