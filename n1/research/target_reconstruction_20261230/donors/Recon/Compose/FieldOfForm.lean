import Recon.Proof.FieldLimit

/-! # `FieldOfForm` from its steps -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The split of `FieldOfForm` composes. -/
theorem fieldOfForm_of (hE : EnergyMono) (hS : Smeared) (hT : FormTaylor) : FieldOfForm := by
  classical
  intro H _ _ _ U sp κ hκ P pP
  obtain ⟨M, B, hB⟩ := hT H U sp κ hκ P pP
  choose T T1 T2 using hS H U sp
  let φ : Test →ₗ[ℂ] Module.End ℂ U.smooth := ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℂ) • ((LinearMap.mulLeft ℂ (U.P 0 ^ i)).comp ((LinearMap.mulRight ℂ (U.P 0 ^ (j - i))).comp (T (B j))))
  have ap (h : Test) (v : U.smooth) : (φ h v : H) = ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℂ) • ((U.P 0 ^ i) (T (B j) h ((U.P 0 ^ (j - i)) v)) : H) := by
    simp [φ, LinearMap.sum_apply, Submodule.coe_sum]
  have form (h : Test) (u v : U.smooth) : ⟪(u : H), (φ h v : H)⟫_ℂ = ∫ x, h x * ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℂ) * ⟪((U.P 0 ^ i) (U.move (-x) u) : H), B j ((U.P 0 ^ (j - i)) (U.move (-x) v) : H)⟫_ℂ := by
    simp only [ap, inner_sum, inner_smul_right, form_pow_symm, T1, Finset.mul_sum, form_pow_trans]
    have I (j i : ℕ) : Integrable fun x => h x * ((j.choose i : ℂ) * ⟪(U.move (-x) ((U.P 0 ^ i) u) : H), B j (U.move (-x) ((U.P 0 ^ (j - i)) v) : H)⟫_ℂ) := by
      simpa [mul_left_comm, PoincareRep.move] using (form_int U (B j) h ((U.P 0 ^ i) u) ((U.P 0 ^ (j - i)) v)).const_mul (j.choose i : ℂ)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => I j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => I j i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [PoincareRep.move]; ring)
  refine ⟨φ, ⟨⟨2 * M, fun k => ?_⟩, ?_⟩, ?_⟩
  · choose C s hC using fun j => T2 (B j)
    let s' := (Finset.range (M + 1)).biUnion fun j => s j (k + j)
    refine ⟨∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |C j (k + j)|, s', fun h v => ?_⟩
    have a : (U.energy k (φ h v) : H) = ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℂ) • (U.energy k ((U.P 0 ^ i) (T (B j) h ((U.P 0 ^ (j - i)) v))) : H) := by
      have : φ h v = ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) • ((U.P 0 ^ i) (T (B j) h ((U.P 0 ^ (j - i)) v))) := by simp [φ, LinearMap.sum_apply]
      rw [this]; simp [map_sum, Submodule.coe_sum]
    rw [a, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i hi => ?_
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_smul, Complex.norm_natCast, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (hE H U sp i j k _ hi').trans ((hC j (k + j) h _).trans ?_)
    rw [← mul_assoc]
    have q : (s j (k + j)).sup (schwartzSeminormFamily ℂ E4 ℂ) h ≤ s'.sup (schwartzSeminormFamily ℂ E4 ℂ) h :=
      Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.subset_biUnion_of_mem (fun j => s j (k + j)) hj)) h
    have e1 := hE H U sp (j - i) j (k + j) v (Nat.sub_le _ _)
    have e2 := hE H U sp 0 (2 * M - 2 * j) (k + j + j) v (Nat.zero_le _)
    rw [show k + j + j + (2 * M - 2 * j) = k + 2 * M by omega, pow_zero, Module.End.one_apply] at e2
    exact mul_le_mul (mul_le_mul (le_abs_self _) q (apply_nonneg _ _) (abs_nonneg _)) (e1.trans e2) (norm_nonneg _) (by positivity)
  · intro y h h' e v
    have : U.move y (φ h v) = φ h' (U.move y v) := by
      refine Move.ext_weak U fun w => ?_
      change ⟪(w : H), U.trans y (φ h v : H)⟫_ℂ = _
      rw [Move.inner_trans, form h' w]
      refine ((form h (U.move (-y) w) v).trans ?_).trans (integral_add_right_eq_self _ y)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have a (z : U.smooth) : U.move (-(x + y)) (U.move y z) = U.move (-x) z := Subtype.ext (by
        change U.trans _ (U.trans _ _) = U.trans _ _; rw [← U.trans_add]; congr 1; abel_nf)
      have a' (z : U.smooth) : U.move (-x) (U.move (-y) z) = U.move (-(x + y)) z := Subtype.ext (by
        change U.trans _ (U.trans _ _) = U.trans _ _; rw [← U.trans_add]; congr 1; abel_nf)
      simp only [e, a, a']
    exact congrArg Subtype.val this
  · intro h ε hε u v v' hv
    let u' : U.smooth := ⟨heat U κ ε u, Band.smear_mem_smooth U _ u⟩
    refine (form h u' v').trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only
    rw [hB ε hε (U.trans (-x) u) (U.trans (-x) v) (U.move (-x) u') (U.move (-x) v') (Band.smear_trans U _ u _).symm
      (by change U.trans (-x) (v' : H) = _; rw [hv]; exact (Band.smear_trans U _ v _).symm)]

end Recon
