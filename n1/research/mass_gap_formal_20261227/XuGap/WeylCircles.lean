import XuGap.RayToCircle
import XuGap.GapFromCircles

/-!
# The complementary supercharge in both chiralities

For a normalized first column the determinant-one second column has
the same norm. The charge in the displacement is the second one.
The two inner variations in the estimate still use the first column.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}
variable {A : CompressedSpinor H} {z : WeylPair} {p : CirclePrimitive O H}
    (d : UnfilteredRay O V S T A c w p z u Q)

variable {L ι : Type} [Group L] [TopologicalSpace L] {X : ContinuumSector S L ι}

def spinPartner (z : WeylPair) : WeylPair := ![-conj (z 1),conj (z 0)]

theorem spinPartner_unit (h : spinRay z 0 = 1) : spinRay (spinPartner z) 0 = 1 := by
  simpa [spinRay_time,spinPartner,add_comm] using h

theorem spinPartner_det (h : spinRay z 0 = 1) :
    z 0 * spinPartner z 1 - z 1 * spinPartner z 0 = 1 := by
  change z 0 * conj (z 0) - z 1 * -conj (z 1) = _
  rw [mul_neg,sub_neg_eq_add,Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,
    ← spinRay_time,h,Complex.ofReal_one]

theorem spinPartner_conj (z : WeylPair) : spinPartner (conj z) = conj (spinPartner z) := by
  ext i
  fin_cases i <;> simp [spinPartner]

theorem CirclePrimitive.right (p : CirclePrimitive O H) (R : ℝ)
    (h : ∀ z : WeylPair, spinRay z 0 = 1 → ⟪w,spinRay z⟫_ℝ = 0 →
      ∃ d : UnfilteredRay O V S (S.shellMotion X.ground) A c w p z z
        (X.rayBar (spinPartner z)), Nonempty (RayFields d)) :
    CircleData O V (S.shellMotion X.ground) R A c w := by
  refine ⟨p.total,fun z hz hw χ _ => ?_⟩
  obtain ⟨d,⟨a⟩⟩ := h z hz hw
  refine d.circle a (J := LinearIsometryEquiv.refl ℝ Momentum)
    (fun _ _ => rfl) (fun _ => rfl) rfl ?_ ?_ χ R
  · exact fun _ he => ⟨(X.polar_cut _ he).2,fun x => (X.polar_move _ he x).2⟩
  exact fun _ he _ => ⟨(X.polar_cost _ (spinPartner_unit hz) he).2,
    (X.polar_zero _ he).2,(X.polar_inter _ he).2⟩

theorem CirclePrimitive.left (p : CirclePrimitive O H) (R : ℝ)
    (h : ∀ z : WeylPair, spinRay z 0 = 1 → ⟪w,spinRay z⟫_ℝ = 0 →
      ∃ d : UnfilteredRay O V S (S.shellMotion X.ground).reflect A (conj c) w p z (conj z)
        (X.rayQ (spinPartner (conj z))), Nonempty (RayFields d)) :
    CircleData O V (S.shellMotion X.ground).reflect R A (conj c) w := by
  refine ⟨p.total,fun z hz hw χ _ => ?_⟩
  obtain ⟨d,⟨a⟩⟩ := h z hz hw
  refine d.circle a (J := pauliFlip) (fun _ _ => rfl)
    (fun k => by simp [pauliFlip_axis]) (pauliFlip_ray z) ?_ ?_ χ R
  · exact fun _ he => ⟨(X.polar_cut _ he).1,fun x => (X.polar_move _ he x).1⟩
  exact fun _ he _ => ⟨(X.polar_cost _ (spinPartner_unit (spinRay_conj_one z hz)) he).1,
    (X.polar_zero _ he).1,(X.polar_inter _ he).1⟩

#print axioms XuGap.spinPartner_unit
#print axioms XuGap.spinPartner_det
#print axioms XuGap.spinPartner_conj
#print axioms XuGap.CirclePrimitive.right
#print axioms XuGap.CirclePrimitive.left

end XuGap
