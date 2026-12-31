import ChargeLimit.Distant
import ChargeLimit.CompactVectors

/-! Separating property of the vacuum for homogeneous local field
polynomials on the original Wightman domain. The two-line argument
uses only the spectrum, covariance and locality of the target and
compact-word totality. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical

variable {T : QuantumTheory} {p : Bool} {r : ℝ} {A B : Op T}

theorem compact_total (W : IsWightman T) {x : T.H}
    (h : ∀ w : Word, CompactWord w → ⟪x,(vec (kin W) w:T.H)⟫_ℂ = 0) : x = 0 := by
  apply (CompactVectors.dense W).eq_of_inner_left ℂ
  rintro _ ⟨u,hu,rfl⟩
  rw [inner_zero_left]
  change ⟪x,(u:T.H)⟫_ℂ = 0
  induction hu using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨w,hw⟩,rfl⟩ := hb
    exact h w hw
  | zero => rw [Submodule.coe_zero,inner_zero_right]
  | add _ _ _ _ ht hs => rw [Submodule.coe_add,inner_add_right,ht,hs,add_zero]
  | smul z _ _ ht => rw [Submodule.coe_smul,inner_smul_right,ht,mul_zero]

/-- If an operator with a formal adjoint annihilates every compact
vacuum word translated far enough in this strip, the operator is zero
on the entire field domain. The strip may depend on the word. -/
theorem strip_detect (W : IsWightman T) (ha : Adj A B)
    (h : ∀ w, CompactWord w → ∃ R : ℝ, ∀ s : ℝ, R < s → ∀ t : ℝ, |t| < 1 →
      A (act (kin W) (point (s • Spectrum.right) + atTime t) 1 (vec (kin W) w)) = 0) :
    A = 0 := by
  have hh (b : T.domain) : (B b:T.H) = 0 := by
    apply compact_total W
    intro w hw
    obtain ⟨R,hR⟩ := h w hw
    apply Spectrum.from_strip W _ _ (R:=R)
    intro s hs t ht
    change ⟪(B b:T.H),
      (act (kin W) (point (s • Spectrum.right) + atTime t) 1 (vec (kin W) w):T.H)⟫_ℂ = 0
    rw [ha _ _,hR s hs t ht,Submodule.coe_zero,inner_zero_right]
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  change (A u:T.H) = (0:T.domain)
  rw [Submodule.coe_zero]
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [← ha _ _,hh,inner_zero_left]

theorem LocalAt.separating (W : IsWightman T) (h : LocalAt T 0 r p A)
    (hz : A (vacuum (kin W)) = 0) : A = 0 := by
  obtain ⟨B,hB⟩ := h.adjoint (kin W)
  exact strip_detect W hB (h.strip_zero (kin W) hz)

end ChargeLimit.Physical
