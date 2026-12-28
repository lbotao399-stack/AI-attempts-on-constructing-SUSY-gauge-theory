import XuGap.LineWords

/-!
# The exact and gradient pieces of the displacement

The two odd-odd terms stay in their original order throughout.
Each variation is taken on the external band of the entire word.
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

variable {u z : WeylPair} {s a d b : V}

variable (A : MovingSite F x u z s a d b) {r c : ℝ}

include A in
theorem MovingSite.cross_terms (h : r • x ≠ r • (-x)) (hc : 0 < c) :
    let j := C.pair physicalUnit h
    let t := F.speed physicalUnit x
    let n := fun w => F.rightHook.direction w u (conj u)
    bandAct (Z.spinBandBar c (conj z)) false (C.lineM x s a d b r c) =
      j (F.rightHook.q z b) s c - j s (F.rightHook.q z b) c +
        ((j (t s) a c - j d (n s) c) + (j (n s) d c - j a (t s) c)) := by
  have h₁ := C.pair_bar physicalUnit h z A.primitive A.scalar hc
  have h₂ := C.pair_bar physicalUnit h z A.scalar A.primitive hc
  have h₃ := C.pair_bar physicalUnit h z A.velocity A.current hc
  have h₄ := C.pair_bar physicalUnit h z A.current A.velocity hc
  have hh : c * (physicalUnit : ℝ) = c := mul_one _
  simp only [hh,Bool.true_xor,Bool.false_xor,Bool.not_true,if_true,Bool.false_eq_true,
    if_false,A.closed,A.first,A.along,map_zero,LinearMap.zero_apply,Pi.zero_apply,
    zero_add,add_zero,← sub_eq_add_neg] at h₁ h₂ h₃ h₄
  rw [C.lineM_eq h,map_add,map_sub,map_add,h₁,h₂,h₃,h₄]

include A in
theorem MovingSite.displace (h : r • x ≠ r • (-x)) (hc : 0 < c) :
    C.lineSlope h s a c =
      translationAction (J.rayMoment c u) (C.lineN x s d r c) +
      bandAct (Z.spinBandBar c (conj z)) false (C.lineM x s a d b r c) := by
  have h₁ := C.pair_ray physicalUnit h u d s hc
  have h₂ := C.pair_ray physicalUnit h u s d hc
  have hh : c * (physicalUnit : ℝ) = c := mul_one _
  rw [hh] at h₁ h₂
  rw [C.lineN_eq h,map_sub,h₁,h₂,A.cross_terms C h hc]
  simp only [MultipletChart.lineSlope,A.curl,map_add,LinearMap.add_apply,Pi.add_apply]
  abel

#print axioms XuGap.MovingSite.cross_terms
#print axioms XuGap.MovingSite.displace

end XuGap
