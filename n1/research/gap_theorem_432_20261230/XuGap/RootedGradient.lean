import XuGap.PolarCurl
import XuGap.PolarRead
import XuGap.RayScale

/-!
# The measured gradient on a circle

K carries the point value of the integrated primitive at each
energy. Translation and differentiation on the shell test are
performed before the error is estimated. K needs no uniform bound.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

variable (T : ShellTranslations P Ω)
    {A : CompressedSpinor H} {v : ℂ} {w : Momentum}

def shellFrequency : (ℝ → ℝ → H →L[ℂ] H) →ₗ[ℂ] (ℝ → ℝ → H →L[ℂ] H) where
  toFun X E s := ((↑(s*E) : ℂ)*Complex.I) • X E s
  map_add' := by intros; ext E s; simp [smul_add]
  map_smul' := by
    intro c A
    funext E s
    simp only [Pi.smul_apply,RingHom.id_apply,smul_comm _ c]

def ShellTranslations.readTest (B : ℝ → H →L[ℂ] H) :
    𝓢(Momentum,ℂ) →ₗ[ℂ] ℝ → ℝ → H →L[ℂ] H where
  toFun f := T.read f B
  map_add' f g := by rw [T.read_add]; rfl
  map_smul' c f := by rw [T.read_smul]; rfl

def ShellTranslations.gradient (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) :
    WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) →ₗ[ℂ] ℝ → ℝ → H →L[ℂ] H where
  toFun z := shellFrequency.comp (T.readTest (K z))
  map_add' x y := by
    apply LinearMap.ext
    intro f
    change shellFrequency (T.read f (K (x+y))) =
      shellFrequency (T.read f (K x)) + shellFrequency (T.read f (K y))
    rw [map_add,map_add,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro f
    change shellFrequency (T.read f (K (c • x))) = c • shellFrequency (T.read f (K x))
    rw [map_smul,map_smul,map_smul]

def ShellTranslations.orbit (A : CompressedSpinor H) (u : WeylPair) (E : ℝ)
    (x : Momentum) := T.shift E x (onRay A u E)

def ShellTranslations.RootedGradient (S : ℝ) (A : CompressedSpinor H) (v : ℂ)
    (w : Momentum) : Prop :=
  ∃ K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H, ∀ u : WeylPair,
    spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 → ∀ χ : CompactTransfer,
    (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
    ShellEstimate P Ω S (7/2) (1/2)
      (fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (T.orbit A u E) -
        T.gradient K (conj u) (χ.directional (spinRay u)).test E s)

variable [CompleteSpace H]

theorem ShellTranslations.circle (hv : v ≠ 0) (hw : ‖w‖ = 1)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : T.RootedGradient S A v w) :
    CircleGradient (T.polar S (7/2) (1/2) A) w := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨d,hd⟩ := fixed_root_inverse hv hw
  let L := (shellClass P Ω S (7/2) (1/2)).comp (T.smooth d)
  apply ray_scale_cancel _ ((T.gradient K).compr₂ L)
  intro u hu he χ hχ
  rw [χ.symbol_ray]
  exact T.unroot d χ hd (hb u hu) (hK u hu he χ hχ)

def ShellTranslations.curlRead (A : CompressedSpinor H) (χ : CompactTransfer)
    (u v z : WeylPair) :=
  T.read (χ.symbol u z).test (A v z z) - T.read (χ.symbol v z).test (A u z z)

theorem ShellTranslations.curl_estimate (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → T.RootedGradient S A v w)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair) :
    ShellEstimate P Ω S (7/2) (1/2) (lowShell (T.curlRead A χ u y z)) := by
  apply shellClass_eq.mp
  exact eliminate_gradient hc (fun w hw ht => T.circle hv hw hb (h w hw ht)) u y z

end XuGap
