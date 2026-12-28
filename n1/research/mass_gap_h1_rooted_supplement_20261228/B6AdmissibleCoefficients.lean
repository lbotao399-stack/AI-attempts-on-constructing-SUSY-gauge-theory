import XuGap.UnitSeparation

/-!
# Locality and admissibility from the actual finite local tensors

Only the displayed tensor list needs to intertwine the weighted
embedding with the point-field actions. No global operator-domain
extension of the embedding is used.
-/
noncomputable section
namespace XuGap

variable {I V X E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Separated I V}

/-- Locality passes from the actual finite coefficient list to the
angular finite part. -/
theorem Region.local_angular_part (C : Region E) (F : FinitePart)
    (W : AngularWord P X) (a : X) (i : V →ₗ[ℂ] E)
    (h : ∀ k, C.Local (i (W.field a k))) :
    C.Local (i (W.part F a)) := by
  intro l hl
  simp only [AngularWord.part, map_sum, map_smul]
  exact Finset.sum_eq_zero fun k _ => by rw [h k l hl, smul_zero]

variable {Ω A B Z : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [AddCommGroup Z] [Module ℂ Z]
  {D : AngularExpansion Ω A B} {N : AngularWord P (B × Z)}
  {z : Z} {p q : Module.End ℂ V}

omit [AddCommGroup Z] [Module ℂ Z] in
/-- Derive the admissibility input of unit separation from termwise
Euclidean angular covariance and locality on the original local tensor
list. Compatibility of the weighted embedding is tested only there. -/
theorem AngularMotion.admissible_coefficients
    (G : AngularMotion D N z p q) (F : FinitePart) (w : Ω)
    (C : Region E) (J : PointBoost q) (i : V →ₗ[ℂ] E)
    (hlocal : ∀ k, C.Local (i (G.M.field (D.lift w) k)))
    (hpar : ∀ b k, J.parity (G.M.field b k) = G.M.field b k)
    (hstab : ∀ t, ∃ (T : Module.End ℂ B) (R R' : Module.End ℂ A),
      (∀ b, D.d (T b) = R (D.d b)) ∧
      (∀ b, D.d (LinearMap.adjoint T b) = R' (D.d b)) ∧
      R (D.ev w) = D.ev w ∧
      ∀ b k, J.act t (G.M.field b k) =
        (Real.exp (t*2) : ℂ) • G.M.field (T b) k)
    (hp : ∀ k, C.parity (i (G.M.field (D.lift w) k)) =
      i (J.parity (G.M.field (D.lift w) k)))
    (hb : ∀ t k, C.boost t (i (G.M.field (D.lift w) k)) =
      i (J.act t (G.M.field (D.lift w) k))) :
    C.Admissible (i (G.primitive F w)) := by
  obtain ⟨he,hw⟩ := G.point_weights F w J hpar hstab
  apply C.point J i _ (C.local_angular_part F G.M _ i hlocal) _ _ he hw
  · simp only [AngularMotion.primitive, AngularWord.part, map_sum, map_smul, hp]
  · intro t
    simp only [AngularMotion.primitive, AngularWord.part, map_sum, map_smul, hb]

variable [NormedSpace ℝ E] [CompleteSpace E] {J : DottedSpin V Z}

/-- The gradient's angular locality is derived on the same finite list
as its actual linear Wilson constructor. -/
theorem UnitGradient.locality_coefficients (K : UnitGradient D J P E)
    (F : FinitePart) (C : Region E) (z : Z)
    (hp : C.Local (K.i (J.fundamental K.v z)))
    (ha : ∀ k, C.Local (K.i (K.N.field (D.lift K.w,z) k)))
    (hr : ∀ t, 0 ≤ t → C.Local ((K.ray z).field t)) :
    C.Local (K.gradient F z) := by
  apply K.locality F C z hp _ hr
  exact C.local_angular_part F K.N _ K.i ha

#print axioms XuGap.Region.local_angular_part
#print axioms XuGap.AngularMotion.admissible_coefficients
#print axioms XuGap.UnitGradient.locality_coefficients

end XuGap
