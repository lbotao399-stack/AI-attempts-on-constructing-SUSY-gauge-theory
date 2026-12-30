import VirGlobal
import VirDense

/-!
# A common real interval determines the boost at every rapidity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}
variable {V W : ℝ → H ≃ₗᵢ[ℂ] H}

theorem near (p : 0 < r) (a : Develops r f V) (b : Develops r f W)
    (i : ι) {t : ℝ} (h : |t| < r/32) : V t (f i 0) = W t (f i 0) := by
  obtain ⟨F,d,e,j⟩ := a.2.2.2 i
  obtain ⟨G,y,l,m⟩ := b.2.2.2 i
  have z : 0 < r/32 := by positivity
  have u : (0:ℂ) ∈ Tube (r/32) := by simpa [Tube] using z
  have n : ball (0:ℂ) (r/32) ⊆ Tube (r/32) :=
    fun x hx => (abs_re_le_norm x).trans_lt (mem_ball_zero_iff.mp hx)
  have f₀ : F 0 = f i 0 := by simpa using e 0 (by rwa [abs_zero])
  have g₀ : G 0 = f i 0 := by simpa using l 0 (by rwa [abs_zero])
  have h₀ : (0:ℂ) - t * I ∈ ball (0:ℂ) (r/32) := by
    simpa [mem_ball_zero_iff] using h
  rw [← f₀,← j 0 u t,f₀,← g₀,← m 0 u t]
  apply ext_inner_left ℂ
  intro v
  refine LorentzReflect.uniqueness z
    ((innerSL ℂ v).differentiable.comp_differentiableOn (d.mono n))
    ((innerSL ℂ v).differentiable.comp_differentiableOn (y.mono n)) ?_ h₀
  intro x hx
  change ⟪v,F x⟫_ℂ = ⟪v,G x⟫_ℂ
  rw [e x hx,l x hx]

theorem unique (k : Curves r f) (a : Develops r f V) (b : Develops r f W) : V = W := by
  have e (x) (p : |x| < r/32) : V x = W x := by
    have u : (V x).toContinuousLinearEquiv.toContinuousLinearMap =
        (W x).toContinuousLinearEquiv.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext_on k.dense
      rintro _ ⟨i,rfl⟩
      exact near k.pos a b i p
    exact LinearIsometryEquiv.ext (fun v => DFunLike.congr_fun u v)
  funext t
  obtain ⟨n,l,y⟩ := (small (div_pos k.pos (by norm_num : (0:ℝ) < 32)) t).exists
  rw [unique_step V (LinearIsometryEquiv.ext a.1)
        (fun s t => LinearIsometryEquiv.ext (a.2.1 s t)) t n l,
      unique_step W (LinearIsometryEquiv.ext b.1)
        (fun s t => LinearIsometryEquiv.ext (b.2.1 s t)) t n l,e _ y]

#print axioms VirtualRotation.near
#print axioms VirtualRotation.unique
end VirtualRotation
