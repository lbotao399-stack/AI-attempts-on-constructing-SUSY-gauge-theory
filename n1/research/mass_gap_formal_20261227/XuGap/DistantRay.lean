import XuGap.SpaceRayTest
import XuGap.TwistedWords

/-!
# Compact support moves past a fixed preparation

The energy of the prepared state has no bearing on the distance
where graded locality applies.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : UnitResolution H} {F : ContinuumFields R ι} {i : ι}
    {A B U V : CoreField R.smooth}

theorem DistantWord.ray (h : DistantWord F i A B) (x : Momentum)
    {f : Momentum → SpaceTest} {g : SpaceTest} (hg : HasCompactSupport ⇑g)
    (hf : ∀ y, HasCompactSupport ⇑(f y))
    (hs : ∀ y, tsupport (f y) ⊆ translated y (tsupport g)) :
    ∀ᶠ n : ℕ in atTop, (F.smear i (f (spaceRay n+x))).act * A.act =
      B.act * (F.smear i (f (spaceRay n+x))).act := by
  obtain ⟨K,hk,a⟩ := h
  filter_upwards [apart_ray zero_lt_one (translated_compact x hg) hk] with n hn
  refine a _ (hf _) ?_
  intro y hy z hz
  have hc : y - spaceRay n ∈ translated x (tsupport g) := by
    change y-spaceRay n-x ∈ tsupport g
    rw [sub_sub]
    exact hs _ hy
  apply hn _ hc _ _ z hz
  simp

omit [CompleteSpace H] in
theorem DistantWord.adjoint (A : CoreField R.smooth) (u v : R.smooth) :
    ⟪(u:H),(A.act v:H)⟫_ℂ = ⟪(A.back u:H),(v:H)⟫_ℂ :=
  (A.reverse.formal u v).symm

#print axioms XuGap.DistantWord.ray
#print axioms XuGap.DistantWord.adjoint

end XuGap
