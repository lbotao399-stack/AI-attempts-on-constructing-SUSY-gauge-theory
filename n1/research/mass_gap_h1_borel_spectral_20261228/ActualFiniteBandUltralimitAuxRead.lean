import XuGap.ActualFiniteBandUltralimitCutCoherence
/- Auxiliary bounded componentwise reads before identifying the true
limiting spectral measure. Concatenated pinned Lean4.19 trust-zero
EXIT0, no warnings, all printed declarations standard axioms only. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

/-- Auxiliary componentwise rescaled spectral symbol. The resulting bounded
read is not claimed countably continuous for arbitrary Borel symbols. -/
def auxSymbol (f : FourMomentum → ℂ) (r : ℝ) (p : FourMomentum) :=
  f (r⁻¹ • p)

theorem auxSymbol_bounded {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (r : ℝ) :
    BoundedSymbol (auxSymbol f r) := by
  obtain ⟨hm,C,hC⟩ := hf
  exact ⟨hm.comp ((continuous_const.smul continuous_id : Continuous
    (fun p : FourMomentum => r⁻¹ • p))).measurable,C,fun p => hC _⟩

def auxRead (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (K : ℝ)
    (hk : ∀ p, ‖f p‖ ≤ K) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  mapHilbert U S e he (fun n => S.read (auxSymbol f (e n))) K
    (fun n => S.cost (auxSymbol_bounded hf (e n)) K (fun p => hk _))
    (fun L hL => ⟨L,hL,fun n v hv => by
      have hc : Commute (S.read (auxSymbol f (e n))) (S.cut (e n*L)) := by
        change S.read _ * S.read _ = S.read _ * S.read _
        rw [← S.mul (auxSymbol_bounded hf _) (energySymbol_bounded _),
          ← S.mul (energySymbol_bounded _) (auxSymbol_bounded hf _)]
        exact congrArg S.read (funext fun _ => mul_comm _ _)
      have h := DFunLike.congr_fun hc.eq v
      change S.read _ (S.cut (e n*L) v) = _ at h
      rw [hv] at h
      exact h.symm⟩)

theorem auxRead_bound (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (K : ℝ)
    (hk : ∀ p, ‖f p‖ ≤ K) (v : Hilbert U S e he) :
    ‖auxRead U S e he f hf K hk v‖ ≤ K*‖v‖ := by
  unfold auxRead
  exact mapHilbert_bound U S e he _ K _ _ v

theorem auxRead_product {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    {Kf Kg : ℝ} (hkf : ∀ p, ‖f p‖ ≤ Kf) (hkg : ∀ p, ‖g p‖ ≤ Kg)
    :
    auxRead U S e he (fun p => f p * g p) (hf.product hg) (Kf*Kg)
      (fun p => by rw [norm_mul]; exact mul_le_mul (hkf p) (hkg p) (norm_nonneg _) ((norm_nonneg _).trans (hkf p))) =
      auxRead U S e he f hf Kf hkf * auxRead U S e he g hg Kg hkg := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (fun p => auxSymbol f (e n) p * auxSymbol g (e n) p) (u.seq.val n) =
    S.read (auxSymbol f (e n)) (S.read (auxSymbol g (e n)) (u.seq.val n))
  rw [S.mul (auxSymbol_bounded hf _) (auxSymbol_bounded hg _)]
  rfl

theorem auxRead_cut (L : ℝ) (hL : 0 ≤ L) (hp : ∀ n, 0 < e n) :
    auxRead U S e he (energySymbol L) (energySymbol_bounded L) 1 (energySymbol_unit L) =
      scaledCut U S e he L hL := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead scaledCut
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (auxSymbol (energySymbol L) (e n)) (u.seq.val n) =
    S.read (energySymbol (e n*L)) (u.seq.val n)
  have h : auxSymbol (energySymbol L) (e n) = energySymbol (e n*L) := by
    funext p
    simp only [auxSymbol,energySymbol,Prod.smul_fst,smul_eq_mul]
    congr 1
    rw [inv_mul_le_iff₀ (hp n),mul_comm]
  rw [h]

theorem auxRead_character (x : FourMomentum) :
    auxRead U S e he (translationWave x) (translationWave_bounded x) 1
      (fun p => (translationWave_norm x p).le) = scaledTranslation U S e he x := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead scaledTranslation
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (auxSymbol (translationWave x) (e n)) (u.seq.val n) =
    S.read (translationWave ((e n)⁻¹ • x)) (u.seq.val n)
  have h : auxSymbol (translationWave x) (e n) = translationWave ((e n)⁻¹ • x) := by
    funext p
    simp [auxSymbol,translationWave,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      inner_smul_left,inner_smul_right]
    ring_nf
  rw [h]

theorem auxRead_sub {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    {Kf Kg : ℝ} (hkf : ∀ p, ‖f p‖ ≤ Kf) (hkg : ∀ p, ‖g p‖ ≤ Kg) :
    auxRead U S e he (fun p => f p - g p) (hf.diff hg) (Kf+Kg)
      (fun p => (norm_sub_le _ _).trans (add_le_add (hkf p) (hkg p))) =
      auxRead U S e he f hf Kf hkf - auxRead U S e he g hg Kg hkg := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead
  simp only [ContinuousLinearMap.sub_apply,mapHilbert_embed,← map_sub]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (fun p => auxSymbol f (e n) p - auxSymbol g (e n) p) (u.seq.val n) =
    S.read (auxSymbol f (e n)) (u.seq.val n) - S.read (auxSymbol g (e n)) (u.seq.val n)
  rw [S.sub (auxSymbol_bounded hf _) (auxSymbol_bounded hg _)]
  rfl

theorem auxRead_future_eq {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    {Kf Kg : ℝ} (hkf : ∀ p, ‖f p‖ ≤ Kf) (hkg : ∀ p, ‖g p‖ ≤ Kg)
    (h : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → f p = g p) :
    auxRead U S e he f hf Kf hkf = auxRead U S e he g hg Kg hkg := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (auxSymbol f (e n)) (u.seq.val n) =
    S.read (auxSymbol g (e n)) (u.seq.val n)
  have h' : S.read (auxSymbol f (e n)) = S.read (auxSymbol g (e n)) := by
    apply S.congr (auxSymbol_bounded hf _) (auxSymbol_bounded hg _)
    intro p hp
    apply h
    change ‖(e n)⁻¹ • p.2‖ ≤ (e n)⁻¹ * p.1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (he n))]
    exact mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (he n))
  rw [h']

theorem auxRead_starLaw {f : FourMomentum → ℂ} (hf : BoundedSymbol f)
    {K : ℝ} (hk : ∀ p, ‖f p‖ ≤ K) (x y : Hilbert U S e he) :
    ⟪auxRead U S e he f hf K hk x,y⟫_ℂ =
      ⟪x,auxRead U S e he (fun p => star (f p))
        ⟨Complex.continuous_conj.measurable.comp hf.1,K,fun p => by simpa using hk p⟩ K
        (fun p => by simpa using hk p) y⟫_ℂ := by
  induction x,y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u v =>
    change ⟪auxRead U S e he f hf K hk (embed U S e he u),embed U S e he v⟫_ℂ =
      ⟪embed U S e he u,auxRead U S e he (fun p => star (f p)) _ K _
        (embed U S e he v)⟫_ℂ
    unfold auxRead
    simp only [mapHilbert_embed,embed_inner]
    change actualUltraLimit U (fun n => ⟪S.read (auxSymbol f (e n)) (u.seq.val n),v.seq.val n⟫_ℂ) =
      actualUltraLimit U (fun n => ⟪u.seq.val n,S.read (fun p => star (auxSymbol f (e n) p)) (v.seq.val n)⟫_ℂ)
    congr 1
    funext n
    exact S.starLaw (auxSymbol_bounded hf _) _ _


#print axioms XuGap.ActualUltraPreHilbert.auxSymbol_bounded
#print axioms XuGap.ActualUltraPreHilbert.auxRead_bound
#print axioms XuGap.ActualUltraPreHilbert.auxRead_product
#print axioms XuGap.ActualUltraPreHilbert.auxRead_cut
#print axioms XuGap.ActualUltraPreHilbert.auxRead_character
#print axioms XuGap.ActualUltraPreHilbert.auxRead_sub
#print axioms XuGap.ActualUltraPreHilbert.auxRead_future_eq
#print axioms XuGap.ActualUltraPreHilbert.auxRead_starLaw
end ActualUltraPreHilbert
end XuGap
