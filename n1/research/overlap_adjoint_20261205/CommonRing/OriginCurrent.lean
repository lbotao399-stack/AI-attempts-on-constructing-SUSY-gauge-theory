import CommonRing.RegisteredStar

/-! The reality check involves only the even matrices of the four physical currents. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : ActualRNU18Registry J W Λ} (L : MatrixLabels G.sector)
    (tag : ∀ i, G.F.parity i = i.1)
    (same : ∀ w, (G.F.conjugate (true,w)).2 = (G.F.conjugate (false,w)).2)

theorem origin_adjoint (a : Bool × W) (j k : ℕ) (u v : H) :
    originMatrix G.sector (G.sector.fields.conjugate a) j k u v =
      conj (originMatrix G.sector a k j v u) := by
  unfold originMatrix
  rw [← actualDiagonalPoint_singleBand,← actualDiagonalPoint_singleBand,
    G.sector.fields.adjoint]
  rfl

include L tag same in
theorem origin_reality (a b : W) (ha : G.a G.z a = a) (hb : G.a G.z b = b)
    (he : ∀ j k u v, originMatrix G.sector (false,b) j k u v =
      conj (originMatrix G.sector (false,a) k j v u)) :
    G.sector.fields.conjugate (false,a) = (false,b) := by
  rw [registered_conjugate tag same]
  congr 1
  apply sub_eq_zero.mp
  apply L.injective
  intro f p
  rw [map_sub,sub_eq_zero]
  cases p
  · exact compact_of_matrix G.sector _ _ (fun j k u v => by
      rw [← registered_conjugate tag same,origin_adjoint,he]) f
  · have h := registered_adjoint L tag same f true a
    rw [fixed_odd_zero L tag a ha] at h
    rw [fixed_odd_zero L tag b hb]
    exact h.unique (fun x y => by simp)

#print axioms XuGap.NativeSchwartz.origin_adjoint
#print axioms XuGap.NativeSchwartz.origin_reality
end XuGap.NativeSchwartz
