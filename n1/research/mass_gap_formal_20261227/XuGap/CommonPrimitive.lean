import XuGap.RotationSlot
import XuGap.RayRemainder

/-!
# The first primitive as one linear map for the entire circle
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

def UnitGradient.physical (K : UnitGradient D S P (H →L[ℂ] H))
    (C : MultipletChart Z F) (L : FinitePart) (n : ℕ) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  C.full.comp (S.fundamental K.v + K.angular L) +
    (J.restore n).comp (integratedLinear L K.ray K.lin K.hlin)

theorem UnitGradient.physical_apply (K : UnitGradient D S P (H →L[ℂ] H))
    (C : MultipletChart Z F) (L : FinitePart) (n : ℕ) (z : WeylPair) (c : ℝ) :
    K.physical C L n z c = C.full (S.fundamental K.v z + K.angular L z) c +
      J.restore n ((K.ray z).integrated L) c := rfl

variable {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
  {R : RotationFields V} {A' : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
  {g : DottedFrame S (conj u) R.q} {β : PointBoost R.q} {sh : RotationShell R A' φ I'}
  (h : CollisionDescent K L g u β sh)
  (G : AngularMotion D K.N (conj u) (R.along u) R.q)

def CollisionDescent.localB : V := h.primitive + G.primitive L K.w

omit [CompleteSpace H] in
theorem CollisionDescent.local_split :
    meanComponent L h.U u + G.U.part L (D.ev K.w) =
      R.along u (S.fundamental K.v (conj u) + K.angular L (conj u)) +
        R.q (h.localB G) + R.along u (g.higher K.v) := by
  have e : G.U.part L (D.ev K.w) = R.along u (K.angular L (conj u)) +
      R.q (G.primitive L K.w) := G.displacement L K.w K.L K.hL
  rw [h.identity,e,CollisionDescent.localB,map_add,map_add]
  abel

theorem CollisionDescent.local_action (k : RotationSlot F R u z)
    (hc : 0 < c) (ha : C.HasParity false (h.localB G)) :
    C.full (meanComponent L h.U u + G.U.part L (D.ev K.w)) c =
      J.rayAct u c (C.full (S.fundamental K.v (conj u) + K.angular L (conj u)) c) +
        bandAct (Z.spinBandBar c (conj z)) false (C.full (h.localB G) c) +
        J.rayAct u c (C.full (g.higher K.v) c) := by
  rw [h.local_split G,map_add,map_add,Pi.add_apply,Pi.add_apply,k.momentum C hc,
    k.read C hc ha.1,k.momentum C hc]

#print axioms XuGap.UnitGradient.physical_apply
#print axioms XuGap.CollisionDescent.local_split
#print axioms XuGap.CollisionDescent.local_action

end XuGap
