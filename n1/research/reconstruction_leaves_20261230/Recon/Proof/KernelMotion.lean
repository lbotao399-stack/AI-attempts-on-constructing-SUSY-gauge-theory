import Recon.Compose.Kernel

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

theorem coords_euc (x : E4) : !₂[(euc x 0 0).re, -(euc x 0 1).im, -(euc x 0 1).re, -(euc x 0 0).im] = x := by
  rw [UnitaryMean.euc_val]
  ext i; fin_cases i <;> simp

theorem mv_of {g : SL2 × SL2} {x x' : E4} (h : euc x' = g.1.1 * euc x * g.2.1ᵀ) : mv g x = x' := by
  rw [mv, ← h, coords_euc]

theorem motion : Motion := by
  constructor
  · rintro ⟨A, B⟩ ⟨hA, hB⟩ x
    obtain ⟨R, hR⟩ := exists_rotation A B hA hB
    have e : mv (A, B) x = R x := mv_of (hR x)
    rw [e]; exact ⟨hR x, R.norm_map x⟩
  · have c1 (i j) : Continuous fun p : (SL2 × SL2) × E4 => p.1.1.1 i j :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).matrix_elem i j)
    have c2 (i j) : Continuous fun p : (SL2 × SL2) × E4 => p.1.2.1 i j :=
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).matrix_elem i j)
    have c3 (i j) : Continuous fun p : (SL2 × SL2) × E4 => euc p.2 i j := by
      simp only [euc, Matrix.sum_apply, Matrix.smul_apply]; fun_prop
    have c4 (i j) : Continuous fun p : (SL2 × SL2) × E4 => (p.1.1.1 * euc p.2 * p.1.2.1ᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum _ fun k _ => (continuous_finset_sum _ fun k' _ => (c1 _ _).mul (c3 _ _)).mul (c2 _ _)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_re.comp (c4 0 0)
    · exact (continuous_im.comp (c4 0 1)).neg
    · exact (continuous_re.comp (c4 0 1)).neg
    · exact (continuous_im.comp (c4 0 0)).neg

theorem uni_compact : IsCompact Uni := by
  have k : IsCompact {A : SL2 | A.1 ∈ unitary M2} := by
    have : IsCompact (Metric.sphere (0 : E4) 1) := isCompact_sphere _ _
    refine (this.image_of_continuousOn (f := UnitaryMean.u) ?_).of_isClosed_subset ?_ ?_
    · have c : ContinuousOn (fun x : E4 => ((‖x‖⁻¹ : ℝ) : ℂ) • euc x) (Metric.sphere 0 1) := by
        have ce : Continuous euc := by unfold euc; fun_prop
        refine ContinuousOn.smul (continuous_ofReal.comp_continuousOn (continuous_norm.continuousOn.inv₀ fun x hx => ?_)) ce.continuousOn
        simp [mem_sphere_zero_iff_norm.1 hx]
      refine continuousOn_iff_continuous_restrict.2 (Continuous.subtype_mk (p := fun A : M2 => A.det = 1)
        (continuousOn_iff_continuous_restrict.1 c) (fun x => ?_) |>.congr fun x => ?_)
      · have hx : (x : E4) ≠ 0 := by rintro h; have := mem_sphere_zero_iff_norm.1 x.2; simp [h] at this
        have := (UnitaryMean.u x).2; rwa [UnitaryMean.u_val hx] at this
      · have hx : (x : E4) ≠ 0 := by rintro h; have := mem_sphere_zero_iff_norm.1 x.2; simp [h] at this
        exact Subtype.ext (UnitaryMean.u_val hx).symm
    · have c : Continuous fun A : SL2 => A.1 := continuous_subtype_val
      have : {A : SL2 | A.1 ∈ unitary M2} = {A : SL2 | Star.star A.1 * A.1 = 1} ∩ {A : SL2 | A.1 * Star.star A.1 = 1} := by
        ext A; exact unitary.mem_iff
      rw [this]
      exact (isClosed_eq (c.star.mul c) continuous_const).inter (isClosed_eq (c.mul c.star) continuous_const)
    · intro A hA
      obtain ⟨w, hw, e⟩ := UnitaryMean.of_unitary A hA
      refine ⟨w, by simpa using hw, Subtype.ext ?_⟩
      rw [UnitaryMean.u_val (by rintro rfl; simp at hw), hw, e]; simp
  have e : Uni = {A : SL2 | A.1 ∈ unitary M2} ×ˢ {A : SL2 | A.1 ∈ unitary M2} := rfl
  rw [e]; exact k.prod k

theorem pol_cont {f : SL2 × SL2 → ℂ} (h : UnitaryMean.Pol f) : Continuous f := by
  obtain ⟨p, hp⟩ := h
  rw [funext hp]
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => ?_)
  obtain ⟨c, i, j⟩ := i
  cases c
  · simpa [entries] using (continuous_subtype_val.comp continuous_snd).matrix_elem i j
  · simpa [entries] using (continuous_subtype_val.comp continuous_fst).matrix_elem i j

/-- The mean only sees unitary pairs. -/
theorem m_congr {f f' : SL2 × SL2 → ℂ} (h : ∀ g ∈ Uni, f g = f' g) : UnitaryMean.m f = UnitaryMean.m f' := by
  unfold UnitaryMean.m
  congr 2
  funext p
  exact h _ ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩

theorem mv_mem {g : SL2 × SL2} (hg : g ∈ Uni) {ρ : ℝ} {p : E4 × E4} (hp : p ∈ Near ρ) : (mv g p.1, mv g p.2) ∈ Near ρ := by
  obtain ⟨A, B⟩ := g
  obtain ⟨R, hR⟩ := exists_rotation A B hg.1 hg.2
  have e (x) : mv (A, B) x = R x := mv_of (hR x)
  rw [e, e]
  exact ⟨fun h => hp.1 (R.injective h), by simpa using hp.2.1, by simpa using hp.2.2⟩

theorem near_mv {g : SL2 × SL2} (hg : g ∈ Uni) {ρ : ℝ} (x y : E4) : (mv g x, mv g y) ∈ Near ρ ↔ (x, y) ∈ Near ρ := by
  obtain ⟨A, B⟩ := g
  obtain ⟨R, hR⟩ := exists_rotation A B hg.1 hg.2
  have e (x) : mv (A, B) x = R x := mv_of (hR x)
  rw [e, e]; simp [Near]

theorem mv_mul {g h : SL2 × SL2} (hg : g ∈ Uni) (hh : h ∈ Uni) (x : E4) : mv (g * h) x = mv g (mv h x) := by
  refine mv_of ?_
  rw [(motion.1 g hg _).1, (motion.1 h hh _).1]
  simp only [Prod.fst_mul, Prod.snd_mul, SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem rot_mul (T : Theory) (g h : SL2 × SL2) (V : T.L) : T.rot (g * h) V = T.rot g (T.rot h V) := by rw [map_mul]; rfl

theorem phi_turn {T : Theory} {N : ℕ} (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (x y : E4)
    {g h : SL2 × SL2} (hg : g ∈ Uni) (hh : h ∈ Uni) :
    phi T S d ρ (ℓ ∘ₗ T.rot h) V W (x, y) (g * h) = phi T S d ρ ℓ (T.rot h V) (T.rot h W) (mv h x, mv h y) g := by
  have r (j) : (ℓ ∘ₗ T.rot h) (T.rot (g * h)⁻¹ (d j)) = ℓ (T.rot g⁻¹ (d j)) := by
    rw [LinearMap.comp_apply, ← rot_mul]; congr 3; group
  unfold phi
  by_cases k : (x, y) ∈ Near ρ
  · rw [if_pos k, if_pos ((near_mv hh x y).2 k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [r j, mv_mul hg hh, mv_mul hg hh, rot_mul, rot_mul]
  · rw [if_neg k, if_neg ((near_mv hh x y).not.2 k)]

theorem cov_dual {T : Theory} {N : ℕ} {S : Fin N → Num T} {d : Fin N → T.L} {ρ : ℝ} {D : Coeff T} (hD : IsMean T S d ρ D)
    {h : SL2 × SL2} (hh : h ∈ Uni) (x y : E4) (V W : T.L) (ℓ : T.L →ₗ[ℂ] ℂ) :
    ℓ (D (mv h x) (mv h y) (T.rot h V) (T.rot h W)) = ℓ (T.rot h (D x y V W)) :=
  (hD _ _ _ _ ℓ).trans <| (m_congr fun _ hg => (phi_turn S d ρ ℓ V W x y hg hh).symm).trans <|
    (UnitaryMean.m_right (phi T S d ρ (ℓ ∘ₗ T.rot h) V W (x, y)) h hh.1 hh.2).trans (hD x y V W (ℓ ∘ₗ T.rot h)).symm

theorem mean_covariant : MeanCovariant := by
  intro T N S d ρ D hD A B hA hB x y x' y' hx hy V W
  have hx' : mv (A, B) x = x' := mv_of hx
  have hy' : mv (A, B) y = y' := mv_of hy
  subst hx' hy'
  exact dual_ext fun ℓ => cov_dual hD (h := (A, B)) ⟨hA, hB⟩ x y V W ℓ

end Recon.Regular
#print axioms Recon.Regular.motion
#print axioms Recon.Regular.mean_covariant
#print axioms Recon.Regular.uni_compact
