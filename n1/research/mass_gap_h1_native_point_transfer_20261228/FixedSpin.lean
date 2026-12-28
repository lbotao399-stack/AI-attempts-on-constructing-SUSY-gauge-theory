import D4Bridge.FixedSmooth

/-! Keep the spin arguments throughout the quotient. The fixed-radius
test gives the two extra powers only after the energy tends to zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

variable (T : ShellTranslations P o) (A : CompressedSpinor H)
    {v : ℂ} {w : Momentum}

def fixedSpin (a b : ℝ) :
    𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm ((ℝ → ℝ → H →L[ℂ] H) ⧸ fixedRadius H a b) where
  toFun g := A.post ((fixedRadius H a b).mkQ.comp (T.read g))
  map_add' g f := by
    ext u z x
    simp only [SpinForm.post_apply,LinearMap.comp_apply,T.read_add,
      LinearMap.add_apply,map_add]
  map_smul' c g := by
    ext u z x
    simp only [SpinForm.post_apply,LinearMap.comp_apply,T.read_smul,
      LinearMap.smul_apply,map_smul,RingHom.id_apply]

def sharpGradient (v : ℂ) (w : Momentum) : Prop :=
  ∃ K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H, ∀ u : WeylPair,
    spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 → ∀ χ : CompactTransfer,
    (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
    (fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (T.orbit A u E) -
      T.gradient K (conj u) (χ.directional (spinRay u)).test E s)
      ∈ fixedRadius H (7/2) (5/2)

variable [CompleteSpace H] {T A}

theorem fixed_circle (hv : v ≠ 0) (hw : ‖w‖ = 1)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : sharpGradient T A v w) :
    CircleGradient (fixedSpin T A (7/2) (5/2)) w := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨d,hd⟩ := fixed_root_inverse hv hw
  let L := (fixedRadius H (7/2) (5/2)).mkQ.comp (T.smooth d)
  apply ray_scale_cancel _ ((T.gradient K).compr₂ L)
  intro u hu he χ hχ
  rw [χ.symbol_ray]
  exact fixed_unroot T d χ hd (hb u hu) (hK u hu he χ hχ)

theorem fixed_cancel (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient T A v w)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair) :
    T.curlRead A χ u y z ∈ fixedRadius H (7/2) (5/2) := by
  apply (Submodule.Quotient.eq (fixedRadius H (7/2) (5/2))).mp
  exact eliminate_gradient hc (fun w hw ht => fixed_circle hv hw hb (h w hw ht)) u y z

#print axioms XuGap.NativeSchwartz.fixedSpin
#print axioms XuGap.NativeSchwartz.sharpGradient
#print axioms XuGap.NativeSchwartz.fixed_circle
#print axioms XuGap.NativeSchwartz.fixed_cancel
end XuGap.NativeSchwartz
