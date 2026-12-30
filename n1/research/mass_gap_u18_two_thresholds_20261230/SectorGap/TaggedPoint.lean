import SectorGap.TaggedCharges
import XuGap.ActualTaggedChartRepresents

/-!
# Equality of the raw and quotient point readings

The representative of a class can depend on a choice. Its individual
tags need not agree with an arbitrarily chosen representative of the
same parity component. Compare the compact tests first and use the
uniqueness of their continuous readings.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Tagged.Labels

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} (L : Labels C)

theorem readTest (p : Bool) (v : L.space) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    L.faithful.readTest p f v = C.readTest p f (L.equiv v) := by
  rw [← L.sample f hf]
  exact actualTaggedChart_readTest Z L.operators L.anchors
    (ActualFreeLabelClosure.fromTagged Z.fields L.grade (R C) L.read) L.equiv
    (fun g t w => (L.smear g t w).trans (L.read g t _)) p v f hf

theorem origin (p : Bool) (v : L.space) (a b : J.resolution.smooth) :
    (Z.fields.form (L.faithful.label p v)).read 0 a b =
      (Z.fields.form (C.label p (L.equiv v))).read 0 a b := by
  have value (i : Bool × V) : OriginValue
      (fun f => ⟪(a : H),((Z.fields.smear i f).act b : H)⟫_ℂ)
      ((Z.fields.form i).read 0 a b) :=
    ⟨fun x => (Z.fields.form i).read x a b,(Z.fields.form i).continuous _ _,rfl,
      fun f hf => (Z.fields.sample i f hf a b).symm⟩
  refine (value _).eq (value _) ?_
  intro f hf
  have e : (Z.fields.smear (L.faithful.label p v) f).act =
      (Z.fields.smear (C.label p (L.equiv v)) f).act :=
    (L.faithful.sample f hf p v).symm.trans
      ((L.readTest p v f hf).trans (C.sample f hf p _))
  rw [e]

theorem point (v : L.space) (a b : J.resolution.smooth) :
    L.faithful.point v a b = C.point (L.equiv v) a b :=
  congrArg₂ (· + ·) (L.origin false v a b) (L.origin true v a b)

theorem full (v : L.space) : L.faithful.full v = C.full (L.equiv v) := by
  funext e
  have h (p : Bool) : L.faithful.part p e v = C.part p e (L.equiv v) :=
    (L.faithful.weak e p v).unique (C.weak e p (L.equiv v)) (L.readTest p v)
  rw [L.faithful.split,C.split,h,h]

theorem single {p : Bool} {v : L.space}
    (h : SingleParity F p (L.equiv v)) : SingleParity L.points p v :=
  fun f => (L.smear f _ v).trans (h _)

theorem parity {p : Bool} {v : L.space}
    (h : C.HasParity p (L.equiv v)) : L.faithful.HasParity p v := by
  refine ⟨L.single h.1,fun f hf => ?_⟩
  rw [L.readTest _ _ _ hf]
  exact h.2 f hf

theorem low {p : Bool} {v : L.space} {d : ℝ}
    (h : LowComponent C p (L.equiv v) d) : LowComponent L.faithful p v d := by
  refine ⟨L.parity h.parity,h.weight,?_⟩
  rw [L.full]
  exact h.low

theorem turn {u t : WeylPair} {v w : L.space} {d : ℝ} {A : SpinFrame Z u t}
    (h : A.component C d (L.equiv v) (L.equiv w)) : A.component L.faithful d v w := by
  intro e a b
  rw [L.point,L.point]
  exact h e a b

theorem center {s a : L.space} {z : ℂ}
    (h : C.Centered (L.equiv s) (L.equiv a) z) : L.faithful.Centered s a z := by
  intro c hc
  rw [L.full,L.full]
  exact h c hc

end SectorGap.Tagged.Labels

#print axioms SectorGap.Tagged.Labels.readTest
#print axioms SectorGap.Tagged.Labels.origin
#print axioms SectorGap.Tagged.Labels.point
#print axioms SectorGap.Tagged.Labels.full
#print axioms SectorGap.Tagged.Labels.single
#print axioms SectorGap.Tagged.Labels.parity
#print axioms SectorGap.Tagged.Labels.low
#print axioms SectorGap.Tagged.Labels.turn
#print axioms SectorGap.Tagged.Labels.center
