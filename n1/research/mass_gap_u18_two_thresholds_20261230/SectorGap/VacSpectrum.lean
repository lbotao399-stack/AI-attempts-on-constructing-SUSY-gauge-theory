import SectorGap.VacPrimitive

/-!
# Differentiation under the spectral resolution

Use a scalar bound on every difference quotient. This is strong
differentiability of a vector-valued primitive, including on the
boundary of the upper half-plane.
-/

noncomputable section
namespace SectorGap.Exterior
open Set Filter Topology XuGap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (a : FourMomentum)

theorem read_deriv (y : H) {z : ℂ} (hz : z ∈ upperEdge) :
    HasDerivWithinAt (fun w => S.read (prim a w) y) (S.read (wave a z) y) upperEdge z := by
  classical
  let u (w : ℂ) := if w ∈ upperEdge then w else z
  have hu (w) : u w ∈ upperEdge := by
    unfold u
    split <;> assumption
  let b (w : ℂ) (p : FourMomentum) := slope (fun t => prim a t p) z (u w)
  have hb (w) : BoundedSymbol (b w) := by
    refine ⟨?_,1,slope_bound a hz (hu w)⟩
    simp only [b,slope_def_module,smul_eq_mul]
    exact measurable_const.mul ((prim_symbol a (hu w)).1.sub (prim_symbol a hz).1)
  have diff (w p) : ‖b w p - wave a z p‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (slope_bound a hz (hu w) p)
      (bounded a hz p)).trans_eq (by norm_num))
  have lim (p) : Tendsto (fun w => b w p) (𝓝[upperEdge \ {z}] z) (𝓝 (wave a z p)) := by
    have cv := hasDerivWithinAt_iff_tendsto_slope.mp
      ((prim_deriv a p z).hasDerivWithinAt (s := upperEdge))
    apply cv.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [b,u,if_pos hw.1]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply (S.strong b _ hb (wave_symbol a hz) diff lim y).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [b,u,if_pos hw.1,slope_def_module,smul_eq_mul]
  rw [S.scale _ ((prim_symbol a hw.1).diff (prim_symbol a hz)),
    S.sub (prim_symbol a hw.1) (prim_symbol a hz),
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]

theorem real_wave (ha : ‖a.2‖ ≤ a.1) (t : ℝ) :
    S.read (wave a t) = Complex.exp (t * Complex.I) • S.U (t • a) := by
  rw [JointSpectrum.U,← S.scale _ (translationWave_bounded _)]
  have h : BoundedSymbol (fun p => Complex.exp (t * Complex.I) * translationWave (t • a) p) :=
    BoundedSymbol.product
      (f := fun _ => Complex.exp (t * Complex.I)) ⟨measurable_const,_,fun _ => le_rfl⟩
      (translationWave_bounded _)
  apply S.congr (wave_symbol a (by simp [upperEdge])) h
  intro p hp
  have bound : |⟪a.2,p.2⟫_ℝ| ≤ a.1 * p.1 :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ha hp (norm_nonneg _) ((norm_nonneg _).trans ha))
  have pos : 0 ≤ a.1 * p.1 + ⟪a.2,p.2⟫_ℝ := by linarith [(abs_le.mp bound).1]
  rw [wave,freq,max_eq_right pos,translationWave,timePhase,← Complex.exp_add]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  congr 1
  push_cast
  ring

theorem ray (ha : ‖a.2‖ ≤ a.1) (f : H →L[ℂ] ℂ) (y : H)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, f (S.U (t • a) y) = 0) (t : ℝ) :
    f (S.U (t • a) y) = 0 := by
  have eq (r : ℝ) : f (S.read (wave a r) y) = 0 ↔ f (S.U (r • a) y) = 0 := by
    rw [real_wave S a ha,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,
      mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  apply (eq t).mp
  exact derivative_unique
    (g := fun z => f (S.read (prim a z) y)) (h := fun z => f (S.read (wave a z) y))
    (fun _ h => f.hasFDerivAt.comp_hasDerivWithinAt _ (read_deriv S a y h))
    (hz.mono fun r h => (eq r).mpr h) t

#print axioms SectorGap.Exterior.read_deriv
#print axioms SectorGap.Exterior.real_wave
#print axioms SectorGap.Exterior.ray
end SectorGap.Exterior
