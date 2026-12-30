import Recon.Proof.KernelMotion
import WardLib.Spread

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

theorem inv_uni {g : SL2 × SL2} (hg : g ∈ Uni) : g⁻¹ ∈ Uni := by
  have k (A : SL2) (h : A.1 ∈ unitary M2) : (A⁻¹).1 ∈ unitary M2 := by
    have e : (A⁻¹).1 = Star.star A.1 := by
      have h1 : (A⁻¹).1 * A.1 = 1 := by rw [← SpecialLinearGroup.coe_mul]; simp
      calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * Star.star A.1) := by rw [(unitary.mem_iff.1 h).2, mul_one]
        _ = _ := by rw [← mul_assoc, h1, one_mul]
    rw [e]; exact unitary.star_mem h
  exact ⟨k _ hg.1, k _ hg.2⟩

/-- R3. -/
theorem phi_continuous : PhiContinuous := by
  intro T b N S d ρ hS ℓ V W
  obtain ⟨n, hV⟩ := b.dim_top V
  obtain ⟨m, hW⟩ := b.dim_top W
  obtain ⟨k, e, f, -, xe⟩ := NeutralExp.Avg.coords b n
  obtain ⟨k', e', f', -, xe'⟩ := NeutralExp.Avg.coords b m
  have mc (g : (E4 × E4) × (SL2 × SL2) → E4) (hg : Continuous g) : Continuous fun q : (E4 × E4) × (SL2 × SL2) => mv q.2 (g q) :=
    motion.2.comp (f := fun q : (E4 × E4) × (SL2 × SL2) => (q.2, g q)) (by fun_prop)
  have cs (j i i') : ContinuousOn (fun q : (E4 × E4) × (SL2 × SL2) => S j (mv q.2 q.1.1) (mv q.2 q.1.2) (e i) (e' i')) (Near ρ ×ˢ Uni) :=
    (hS j (e i) (e' i')).comp (f := fun q : (E4 × E4) × (SL2 × SL2) => (mv q.2 q.1.1, mv q.2 q.1.2))
      ((mc _ (by fun_prop)).prodMk (mc _ (by fun_prop))).continuousOn fun q hq => mv_mem hq.2 hq.1
  have cp {F : SL2 × SL2 → ℂ} (h : UnitaryMean.Pol F) : ContinuousOn (fun q : (E4 × E4) × (SL2 × SL2) => F q.2) (Near ρ ×ˢ Uni) :=
    ((pol_cont h).comp continuous_snd).continuousOn
  have main : ContinuousOn (fun q : (E4 × E4) × (SL2 × SL2) => ∑ j, (∑ i, ∑ i', f i (T.rot q.2 V) * f' i' (T.rot q.2 W) *
      S j (mv q.2 q.1.1) (mv q.2 q.1.2) (e i) (e' i')) * ℓ (T.rot q.2⁻¹ (d j))) (Near ρ ×ˢ Uni) :=
    continuousOn_finset_sum _ fun j _ => ContinuousOn.mul (continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun i' _ =>
      ((cp (NeutralExp.Avg.rot_pol b V (f i))).mul (cp (NeutralExp.Avg.rot_pol b W (f' i')))).mul (cs j i i'))
      (cp (NeutralExp.Avg.rot_pol b (d j) ℓ).inv)
  refine main.congr fun q hq => ?_
  rw [phi, if_pos hq.1]
  exact Finset.sum_congr rfl fun j _ => by
    rw [GoT.WardProof.Spread.bilin xe xe' (S j _ _) (b.rot_dim q.2 n V hV) (b.rot_dim q.2 m W hW)]

theorem phi_add₁ {T : Theory} {N : ℕ} (S : Fin N → Num T) (d ρ ℓ V V' W p g) :
    phi T S d ρ ℓ (V + V') W p g = phi T S d ρ ℓ V W p g + phi T S d ρ ℓ V' W p g := by
  unfold phi; split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
theorem phi_add₂ {T : Theory} {N : ℕ} (S : Fin N → Num T) (d ρ ℓ V W W' p g) :
    phi T S d ρ ℓ V (W + W') p g = phi T S d ρ ℓ V W p g + phi T S d ρ ℓ V W' p g := by
  unfold phi; split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
theorem phi_smul₁ {T : Theory} {N : ℕ} (S : Fin N → Num T) (d ρ ℓ) (c : ℂ) (V W p g) :
    phi T S d ρ ℓ (c • V) W p g = c * phi T S d ρ ℓ V W p g := by
  unfold phi; split_ifs <;> simp [Finset.mul_sum, mul_assoc]
theorem phi_smul₂ {T : Theory} {N : ℕ} (S : Fin N → Num T) (d ρ ℓ) (c : ℂ) (V W p g) :
    phi T S d ρ ℓ V (c • W) p g = c * phi T S d ρ ℓ V W p g := by
  unfold phi; split_ifs <;> simp [Finset.mul_sum, mul_assoc]

theorem m_add' {f g : SL2 × SL2 → ℂ} (hf : Integrable (fun p : E4 × E4 => f (UnitaryMean.u p.1, UnitaryMean.u p.2)) UnitaryMean.ν)
    (hg : Integrable (fun p : E4 × E4 => g (UnitaryMean.u p.1, UnitaryMean.u p.2)) UnitaryMean.ν) :
    UnitaryMean.m (fun x => f x + g x) = UnitaryMean.m f + UnitaryMean.m g := by
  rw [UnitaryMean.m, UnitaryMean.m, UnitaryMean.m, integral_add hf hg, mul_add]

/-- R4. -/
theorem mean_linear : MeanLinear := by
  intro T b N S d ρ o hd int
  obtain ⟨k, e, f, he, xe⟩ := NeutralExp.Avg.coords b o
  let B (x y : E4) (i : Fin k) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun V W => UnitaryMean.m (phi T S d ρ (f i) V W (x, y)))
    (fun V V' W => by
      rw [← m_add' (int _ _ _ _) (int _ _ _ _)]; exact congrArg _ (funext fun g => phi_add₁ S d ρ _ V V' W _ g))
    (fun c V W => by rw [smul_eq_mul, ← UnitaryMean.m_mul]; exact congrArg _ (funext fun g => phi_smul₁ S d ρ _ c V W _ g))
    (fun V W W' => by
      rw [← m_add' (int _ _ _ _) (int _ _ _ _)]; exact congrArg _ (funext fun g => phi_add₂ S d ρ _ V W W' _ g))
    (fun c V W => by rw [smul_eq_mul, ← UnitaryMean.m_mul]; exact congrArg _ (funext fun g => phi_smul₂ S d ρ _ c V W _ g))
  have val (x y V W) : (∑ i, (B x y i).compr₂ (LinearMap.toSpanSingleton ℂ T.L (e i))) V W =
      ∑ i, UnitaryMean.m (phi T S d ρ (f i) V W (x, y)) • e i := by
    simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]; rfl
  refine ⟨fun x y => ∑ i, (B x y i).compr₂ (LinearMap.toSpanSingleton ℂ T.L (e i)), fun x y V W => ?_, fun x y V W ℓ => ?_⟩
  · beta_reduce; rw [val]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)
  · have s (g) : phi T S d ρ ℓ V W (x, y) g = ∑ i, phi T S d ρ (f i) V W (x, y) g * ℓ (e i) := by
      have t (j) : ℓ (T.rot g⁻¹ (d j)) = ∑ i, f i (T.rot g⁻¹ (d j)) * ℓ (e i) := by
        conv_lhs => rw [xe _ (b.rot_dim g⁻¹ o _ (hd j))]
        simp only [map_sum, map_smul, smul_eq_mul]
      unfold phi
      split_ifs
      · simp only [t, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp
    beta_reduce
    rw [val, funext s]
    simp only [map_sum, map_smul, smul_eq_mul]
    unfold UnitaryMean.m
    rw [integral_finset_sum _ fun i _ => (int (f i) V W (x, y)).mul_const _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const]; ring

theorem m_close {f : SL2 × SL2 → ℂ} (hf : Integrable (fun p : E4 × E4 => f (UnitaryMean.u p.1, UnitaryMean.u p.2)) UnitaryMean.ν) {c : ℂ} {M : ℝ}
    (h : ∀ g ∈ Uni, ‖f g - c‖ ≤ M) : ‖UnitaryMean.m f - c‖ ≤ M := by
  have p := UnitaryMean.ν_pos
  have p' : 0 < (UnitaryMean.ν Set.univ).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm p)
  have e : UnitaryMean.m f - c = ((UnitaryMean.ν Set.univ).toReal : ℂ)⁻¹ *
      ∫ p, (f (UnitaryMean.u p.1, UnitaryMean.u p.2) - c) ∂UnitaryMean.ν := by
    rw [integral_sub hf (integrable_const c), mul_sub]
    congr 1
    exact (UnitaryMean.m_const c).symm
  have i := norm_integral_le_of_norm_le_const (μ := UnitaryMean.ν) (C := M)
    (f := fun p : E4 × E4 => f (UnitaryMean.u p.1, UnitaryMean.u p.2) - c)
    (Eventually.of_forall fun p => h _ ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩)
  rw [e, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg p'.le, inv_mul_le_iff₀ p', mul_comm]
  exact i

/-- R7. -/
theorem mean_close : MeanClose := by
  intro T b N S d a ρ o dual int D hD κ δ D' V W mem h ℓ
  choose C r r0 h using h
  obtain ⟨ρ', p0, hρ⟩ := exists_below r r0
  have bd (j) : ∃ M : ℝ, ∀ g ∈ Uni, ‖ℓ (T.rot g⁻¹ (d j))‖ ≤ M :=
    uni_compact.exists_bound_of_continuousOn (pol_cont (NeutralExp.Avg.rot_pol b (d j) ℓ).inv).continuousOn
  choose M hM using bd
  by_cases hN : IsEmpty (Fin N)
  · -- no words: all labels of `dim o` are zero
    refine ⟨0, 1, one_pos, fun x y _ => ?_⟩
    have z : D' x y V W = 0 := by rw [← dual _ (mem x y)]; simp
    have : ℓ (D x y V W) = 0 := by
      rw [hD]
      have : phi T S d ρ ℓ V W (x, y) = fun _ => 0 := by funext g; unfold phi; simp
      rw [this, UnitaryMean.m_const]
    rw [map_sub, z, this]; simp
  obtain ⟨j₀⟩ := not_isEmpty_iff.1 hN
  refine ⟨∑ j, C j * M j, ρ', p0, fun x y hp => ?_⟩
  have hp' (j) : (x, y) ∈ Shape κ (r j) := ⟨hp.1, hp.2.1.trans (hρ j), hp.2.2⟩
  have near := (h j₀ x y (hp' j₀)).1
  rw [map_sub, hD]
  refine m_close (int ℓ V W (x, y)) fun g hg => ?_
  have e : ℓ (D' x y V W) = ∑ j, a j (T.rot g (D' x y V W)) * ℓ (T.rot g⁻¹ (d j)) := by
    have k : D' x y V W = T.rot g⁻¹ (T.rot g (D' x y V W)) := by rw [← rot_mul]; simp
    conv_lhs => rw [k, ← dual _ (b.rot_dim g o _ (mem x y))]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [e, phi, if_pos near, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, norm_mul, mul_right_comm]
  have k := (h j x y (hp' j)).2 g hg
  exact mul_le_mul k (hM j g hg) (norm_nonneg _) ((norm_nonneg _).trans k)

end Recon.Regular
#print axioms Recon.Regular.phi_continuous
#print axioms Recon.Regular.mean_linear
#print axioms Recon.Regular.mean_close
