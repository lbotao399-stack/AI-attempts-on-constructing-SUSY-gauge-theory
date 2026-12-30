import XuGap.RayTranslation
import XuGap.UnitSeparation

/-!
# Left rotations on local cohomology

The point identity of Xu §8, Appendix B.1 also follows from the shell argument.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}

variable {l : V}

structure PointRotation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (q : Module.End ℂ V) where
  act : Module.End ℂ V
  ward : ∀ y, q y = 0 → ∃ x, q x = act y

theorem PointRotation.half_exact {q : Module.End ℂ V} (R : PointRotation q)
    {y : V} (h : q y = 0) (h' : R.act y = (1/2:ℂ) • y) :
    ∃ x, q x = y := by
  obtain ⟨x,hx⟩ := R.ward _ h
  exact ⟨(2:ℂ) • x, by rw [map_smul,hx,h',smul_smul]; norm_num⟩

theorem PointRotation.null_identity (R : PointRotation (F.rightHook.q z))
    (src : ScalarSource C s l) {scalar y U : V}
    (hr : scalar - (C.mean s)^2 • l = F.rightHook.q z y)
    (hu : F.rightHook.q z U = F.nullD u scalar)
    (hU : R.act U = (1/2:ℂ) • U)
    (hy : R.act (F.nullD u y) = (1/2:ℂ) • F.nullD u y) :
    ∃ x, U = F.nullD u y + F.rightHook.q z x := by
  have hd : F.rightHook.q z (U - F.nullD u y) = 0 := by
    rw [map_sub,hu,F.null_bar,← hr,map_sub,map_smul,src.null_unit,smul_zero,sub_zero,sub_self]
  obtain ⟨x,hx⟩ := R.half_exact hd (by rw [map_sub,hU,hy,smul_sub])
  exact ⟨x,by rw [hx, add_sub_cancel]⟩

end XuGap
