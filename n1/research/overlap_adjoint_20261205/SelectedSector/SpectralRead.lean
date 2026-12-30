import SelectedSector.Modes
import SelectedSector.Read

/-! Localized reading against one common bra. The bra may already
carry an arbitrary central projection. All estimates here are in the
original scalar measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
    {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    {T : ∀ l, JointSpectrum (K l)} {x y : H} {v : ∀ l, K l}
    {f g : FourMomentum → ℂ}

def SpectralRead (μ : Measure Λ) (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (x y : H) (v : ∀ l, K l) (f : FourMomentum → ℂ) : Prop :=
  Read μ x v (S.read f y) (fun l => (T l).read f (v l))

theorem SpectralRead.add (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    (h : SpectralRead μ S T x y v f) (k : SpectralRead μ S T x y v g) :
    SpectralRead μ S T x y v (fun p => f p + g p) := by
  simp only [SpectralRead,Read,JointSpectrum.add_symbols _ hf hg,ContinuousLinearMap.add_apply,
    inner_add_right]
  exact ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

theorem SpectralRead.scale (hf : BoundedSymbol f) (h : SpectralRead μ S T x y v f) (c : ℂ) :
    SpectralRead μ S T x y v (fun p => c * f p) := by
  simp only [SpectralRead,Read,JointSpectrum.scale _ _ hf,ContinuousLinearMap.smul_apply,
    inner_smul_right]
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem spectral_control (S : JointSpectrum H) (hf : BoundedSymbol f) {b : ℝ}
    (hb : ∀ p, ‖f p‖ ≤ b) (x : H) : ‖⟪x,S.read f x⟫_ℂ‖ ≤ b * ‖x‖^2 := by
  apply (norm_inner_le_norm _ _).trans
  calc
    _ ≤ ‖x‖ * (b * ‖x‖) := mul_le_mul_of_nonneg_left
      ((S.read f).le_of_opNorm_le (S.cost hf b hb) x) (norm_nonneg _)
    _ = _ := by ring

theorem spectral_limit (hv : Integrable (fun l => ‖v l‖^2) μ)
    {a : ℕ → FourMomentum → ℂ} {b : ℝ}
    (ha : ∀ n, BoundedSymbol (a n)) (hg : BoundedSymbol g)
    (hb : ∀ n p, ‖a n p‖ ≤ b) (ht : ∀ p, Tendsto (fun n => a n p) atTop (𝓝 (g p)))
    (h : ∀ n, SpectralRead μ S T x y v (a n)) : SpectralRead μ S T x y v g := by
  have h₀ (p) : ‖g p‖ ≤ b := le_of_tendsto (ht p).norm (Eventually.of_forall fun n => hb n p)
  have hd (n p) : ‖a n p - g p‖ ≤ b+b :=
    (norm_sub_le _ _).trans (add_le_add (hb n p) (h₀ p))
  have hs (l : Λ) : Tendsto (fun n => ⟪v l,(T l).read (a n) (v l)⟫_ℂ) atTop
      (𝓝 ⟪v l,(T l).read g (v l)⟫_ℂ) :=
    tendsto_const_nhds.inner ((T l).strong a g ha hg hd ht (v l))
  have hi := fun n => (h n).1.aestronglyMeasurable
  have he := Eventually.of_forall (f:=ae μ) hs
  have h₁ := hv.const_mul b
  refine ⟨h₁.mono' (aestronglyMeasurable_of_tendsto_ae _ hi he)
    (Eventually.of_forall fun l => spectral_control _ hg h₀ (v l)),?_⟩
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ hi h₁
    (fun n => Eventually.of_forall fun l => spectral_control _ (ha n) (hb n) (v l)) he)
  exact ((tendsto_const_nhds (x:=x)).inner (𝕜:=ℂ) (S.strong a g ha hg hd ht y)).congr'
    (Eventually.of_forall fun n => (h n).2.symm)

#print axioms XuGap.SelectedSector.SpectralRead
#print axioms XuGap.SelectedSector.SpectralRead.add
#print axioms XuGap.SelectedSector.SpectralRead.scale
#print axioms XuGap.SelectedSector.spectral_control
#print axioms XuGap.SelectedSector.spectral_limit
end XuGap.SelectedSector
