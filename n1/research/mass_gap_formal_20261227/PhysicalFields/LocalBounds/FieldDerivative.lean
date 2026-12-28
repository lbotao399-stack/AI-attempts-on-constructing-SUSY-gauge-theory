import LocalBounds.OriginDerivative
/-! The spinor derivative intertwines with the actual four translations.
On the compact test span, these are the negative distributional derivatives. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H


variable {φ : Fields m hookTests Λ}
    {A B : hookTests.compact → Module.End ℂ D} {X Y : H →L[ℂ] H}


omit [CompleteSpace H] in
theorem Compose.multiplet_partial {S : Superalgebra D} (N : PointMultiplet S V τ)
    (w : τ) (i : Fin 4) (x : V) :
    D1.tested N w (D1.partialField N i x) =
      translationAction (S.P i) (D1.tested N w x) := by
  let W := PhysicalHook.test N w
  let L : Module.End ℂ (Module.End ℂ D) := Complex.I •
    (LinearMap.mulRight ℂ (W x) - LinearMap.mulLeft ℂ (W x))
  have hd (u : D1.Vec) : W (D1.d N u x) = L (D1.spin S.P u) := by
    change N.smear w false (N.deriv u.1 u.2 x) + N.smear w true (N.deriv u.1 u.2 x) =
      S.deriv u.1 u.2 (N.smear w false x + N.smear w true x)
    rw [N.hd,N.hd,map_add]
  change W (D1.partialField N i x) = L (S.P i)
  rw [D1.partial_apply,Cartesian.map_cart]
  simp_rw [hd]
  rw [← Cartesian.map_cart,D1.cart_spin]

theorem Compose.span_translates (g : Generators m) (h : A ∈ compactSpan φ)
    (i : Fin 4) (f : hookTests.compact) :
    translationAction (g.π i).act (A f) = -A (testDerivative i f) := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨a,rfl⟩ := h
    have ht := φ.translates g i a f.property
    rw [φ.read_eq a f.property,φ.read_eq a (hookTests.deriv_mem i f.property)] at ht
    exact congrArg Ops.act ht
  | zero => simp only [Pi.zero_apply,map_zero,neg_zero]
  | add A B _ _ ih ik =>
    rw [Pi.add_apply,Pi.add_apply,map_add,ih,ik]
    abel
  | smul c A _ ih => rw [Pi.smul_apply,Pi.smul_apply,map_smul,ih,smul_neg]

theorem Compose.physical_derivative (h : physicalSmears φ M encode)
    (f : Hook.S) (hf : f ∈ Hook.compactTests) (i : Fin 4) (x : V) :
    D1.tested M (encode f) (D1.partialField M i x) =
      -D1.tested M (encode (Hook.D i f)) x := by
  rw [multiplet_partial]
  exact span_translates g (h x) i ⟨f,hf⟩

#print axioms XuGap.Compose.multiplet_partial
#print axioms XuGap.Compose.span_translates
#print axioms XuGap.Compose.physical_derivative
end XuGap
