import XuGap.ActualFiniteBandUltralimitAuxRead
/- Bound-independent auxiliary read for compact-symbol/Riesz construction.
Independent concatenated pinned Lean4.19 trust-zero EXIT0, no warnings. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem auxRead_scale {f : FourMomentum → ℂ} (hf : BoundedSymbol f)
    {K : ℝ} (hk : ∀ p, ‖f p‖ ≤ K) (z : ℂ) :
    auxRead U S e he (fun p => z*f p)
      ⟨measurable_const.mul hf.1,‖z‖*K,fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk p) (norm_nonneg z)⟩
      (‖z‖*K) (fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk p) (norm_nonneg z)) =
      z • auxRead U S e he f hf K hk := by
  apply hilbert_ext_embed
  intro u
  unfold auxRead
  simp only [ContinuousLinearMap.smul_apply,mapHilbert_embed,← map_smul]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.read (fun p => z*auxSymbol f (e n) p) (u.seq.val n) =
    z • S.read (auxSymbol f (e n)) (u.seq.val n)
  rw [S.scale z (auxSymbol_bounded hf _)]
  rfl

def readBounded (f : FourMomentum → ℂ) (hf : BoundedSymbol f) :
    Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  auxRead U S e he f hf (Classical.choose hf.2) (Classical.choose_spec hf.2)

theorem readBounded_eq (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (K : ℝ)
    (hk : ∀ p, ‖f p‖ ≤ K) :
    readBounded U S e he f hf = auxRead U S e he f hf K hk :=
  auxRead_future_eq U S e he hf hf _ _ (fun _ _ => rfl)

theorem readBounded_sub {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    readBounded U S e he (fun p => f p - g p) (hf.diff hg) =
      readBounded U S e he f hf - readBounded U S e he g hg := by
  rw [readBounded_eq U S e he _ _ (Classical.choose hf.2 + Classical.choose hg.2)
    (fun p => (norm_sub_le _ _).trans
      (add_le_add (Classical.choose_spec hf.2 p) (Classical.choose_spec hg.2 p)))]
  exact auxRead_sub U S e he hf hg _ _

theorem readBounded_scale {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (z : ℂ)
    (hf' : BoundedSymbol (fun p => z*f p)) :
    readBounded U S e he (fun p => z*f p) hf' =
      z • readBounded U S e he f hf := by
  rw [readBounded_eq U S e he _ _ (‖z‖*Classical.choose hf.2)
    (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (Classical.choose_spec hf.2 p) (norm_nonneg z))]
  exact auxRead_scale U S e he hf _ z

theorem readBounded_product {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    readBounded U S e he (fun p => f p*g p) (hf.product hg) =
      readBounded U S e he f hf * readBounded U S e he g hg := by
  have hb (p : FourMomentum) : ‖f p * g p‖ ≤ Classical.choose hf.2 * Classical.choose hg.2 := by
    rw [norm_mul]
    exact mul_le_mul (Classical.choose_spec hf.2 p)
      (Classical.choose_spec hg.2 p) (norm_nonneg _) ((norm_nonneg _).trans (Classical.choose_spec hf.2 p))
  rw [readBounded_eq U S e he _ _ _ hb]
  exact auxRead_product U S e he hf hg _ _

theorem readBounded_starLaw {f : FourMomentum → ℂ} (hf : BoundedSymbol f)
    (hf' : BoundedSymbol (fun p => star (f p))) (x y : Hilbert U S e he) :
    ⟪readBounded U S e he f hf x,y⟫_ℂ =
      ⟪x,readBounded U S e he (fun p => star (f p)) hf' y⟫_ℂ := by
  rw [readBounded_eq U S e he _ hf' (Classical.choose hf.2)
    (fun p => by simpa using Classical.choose_spec hf.2 p)]
  exact auxRead_starLaw U S e he hf _ x y


#print axioms XuGap.ActualUltraPreHilbert.auxRead_scale
#print axioms XuGap.ActualUltraPreHilbert.readBounded_eq
#print axioms XuGap.ActualUltraPreHilbert.readBounded_sub
#print axioms XuGap.ActualUltraPreHilbert.readBounded_scale
#print axioms XuGap.ActualUltraPreHilbert.readBounded_product
#print axioms XuGap.ActualUltraPreHilbert.readBounded_starLaw
end ActualUltraPreHilbert
end XuGap
