import XuGap.BoostField

/-!
# The physical odd estimate of Appendix C.2 on every transfer patch
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}

variable (h : X.action.Adapted g E R) (hw : X.BoostWeight g E j i k)
    (he : 0 < E) (hu : E ≤ 1) (hk : X.fields.parity k = true)
    (f : ContDiffBump (0:ℝ)) (hf : 4*1*f.rOut ≤ 1)

include h hw he hu hk hf in
theorem ContinuumSector.BoostWeight.realize :
    Nonempty (OddBoost E j (X.oddCost unitScale k f)
      (fun x => S.fullShift E x (originOp (X.fields.form i) E))) := by
  obtain ⟨w⟩ := h.wave (D := originOp (X.fields.form i) E) he
  exact ⟨{
    frame := X.oddFrame unitScale k f hf hk
    push := X.action.boostPush g E
    contract := X.action.boostPush_norm _ _
    mixed := fun x y => S.fullShift E (x + X.action.unshift g y) (originOp (X.fields.form i) E)
    base := fun x => by rw [X.action.unshift_zero,add_zero]
    orbit := w
    cov := hw.spatial h he hu
  }⟩

include h hw he hu hk hf in
theorem ContinuumSector.BoostWeight.estimate {τ B : ℝ} (ht : 0 < τ)
    (hb : 0 < B) {χ : 𝓢(Momentum, ℂ)} (hs : ∀ q, χ q ≠ 0 → ‖q‖ ≤ B) :
    ‖shellRead χ τ (fun x => S.fullShift E x (originOp (X.fields.form i) E))‖ ≤
      oddPatchCost χ (X.oddCost unitScale k f) B * E^(j+1) * (τ/E)^((3:ℝ)/2) := by
  obtain ⟨a⟩ := hw.realize h he hu hk f hf
  exact a.bound he hu ht hb hs

include hk in
theorem ContinuumSector.odd_estimate {B : ℝ} (hb : 0 < B)
    {χ : 𝓢(Momentum, ℂ)} (hs : ∀ q, χ q ≠ 0 → ‖q‖ ≤ B)
    (a : ∀ E : ℝ, 0 < E → E ≤ 1 →
      ∃ (g : L) (R : Spatial ≃ₗᵢ[ℝ] Spatial), X.action.Adapted g E R ∧ X.BoostWeight g E j i k) :
    ∃ K : ℝ, ∀ E τ : ℝ, 0 < E → E ≤ 1 → 0 < τ →
      ‖shellRead χ τ (fun x => S.fullShift E x (originOp (X.fields.form i) E))‖ ≤
        K * E^(j+1) * (τ/E)^((3:ℝ)/2) := by
  obtain ⟨b,hb'⟩ := exists_short_time 1 zero_le_one
  refine ⟨oddPatchCost χ (X.oddCost unitScale k b) B,?_⟩
  intro E τ hp hq ht
  obtain ⟨l,U,ha,hb''⟩ := a E hp hq
  exact hb''.estimate ha hp hq hk b hb' ht hb hs

#print axioms XuGap.ContinuumSector.BoostWeight.realize
#print axioms XuGap.ContinuumSector.BoostWeight.estimate
#print axioms XuGap.ContinuumSector.odd_estimate

end XuGap
