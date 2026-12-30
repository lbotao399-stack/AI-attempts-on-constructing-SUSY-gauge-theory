import XuGap.ActualCommonRNU18Terminal

/-!
# The tagged U18 labels on an existing point multiplet

Use the two parity components of the same field space. The map on
a physical compact real test is obtained by taking the first slot of
the chart. The test may be recovered after the chart is chosen.
-/
noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped ComplexConjugate

namespace SectorGap.Tagged

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} {F : PointMultiplet Z.fields.susy V τ}

structure Labels (C : MultipletChart Z F) where
  name : ∀ p v, C.label p v = (p,v)
  grade : ∀ i, Z.fields.parity i = i.1
  real : C.realTests
  all : C.allTests
  sign : Module.End ℂ V
  test : ∀ f p v, F.smear f p (sign v) = if p then -F.smear f p v else F.smear f p v

variable {C : MultipletChart Z F}

def test (C : MultipletChart Z F) (f : OriginalRealCompactTest) : τ :=
  (C.test f.val).1

def R (C : MultipletChart Z F) (f : OriginalRealCompactTest) (p : Bool) :
    V →ₗ[ℂ] Module.End ℂ J.resolution.smooth := F.smear (test C f) p

namespace Labels
variable (L : Labels C)

include L in
theorem read (f : OriginalRealCompactTest) (p : Bool) (v : V) :
    R C f p v = (Z.fields.smear (p,v) f.val).act := by
  have h := C.sample f.val f.property.1 p v
  rw [L.name,L.real f.val f.property.1 f.property.2,smul_zero,add_zero] at h
  exact h

include L in
theorem detect (v : V) (e : ∀ f t, R C f t v = 0) : v = 0 := by
  apply F.detects
  intro i t
  obtain ⟨f,hf,hr,h⟩ := L.all i
  rw [map_zero,← h]
  exact e ⟨f,hf,hr⟩ t

def part (p : Bool) : Module.End ℂ V :=
  (1/2:ℂ) • (1 + (if p then -L.sign else L.sign))

theorem add (v : V) : L.part false v + L.part true v = v := by
  simp only [part,Bool.false_eq_true,if_false,if_true,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.neg_apply,Module.End.one_apply]
  module

theorem project (f : OriginalRealCompactTest) (p t : Bool) (v : V) :
    R C f t (L.part p v) = if p = t then R C f t v else 0 := by
  cases p <;> cases t <;> simp [R,part,L.test] <;> module

theorem current (i j : Fin 2) : L.part false (F.J i j) = F.J i j := by
  apply F.detects
  intro t p
  cases p <;> simp [part,L.test,F.hJ] <;> module

include L in
theorem one (v : V) (h : ∀ i, F.smear i true v = 0)
    (f : OriginalRealCompactTest) (p : Bool) :
    actualFreePointSmear Z.fields f p (Finsupp.single (false,v) 1) =
      F.smear (Tagged.test C f) p v := by
  rw [actualFreePointSmear,Finsupp.linearCombination_single,one_smul,L.grade]
  cases p
  · exact (L.read f false v).symm
  · simp [h]

/-- The FZ tensor and both anomalous components retain their original
offsets. All four anchors are literal singleton sources. -/
def anchors : ActualFreeFZAnchors Z.fields where
  fz f := F.fz (Tagged.test C f)
  cX := F.cX
  common f := F.common _
  J i j := Finsupp.single (false,F.J i j) 1
  X := Finsupp.single (false,F.X) 1
  Xstar := Finsupp.single (false,F.Xstar) 1
  Bstar := Finsupp.single (false,F.Bstar) 1
  hJ f p i j := (L.one (F.J i j) (fun t => by simp [F.hJ]) f p).trans (F.hJ _ p i j)
  hX f p := (L.one F.X (fun t => by simp [F.hX]) f p).trans (F.hX _ p)
  hStar f p := (L.one F.Xstar (fun t => by simp [F.hStar]) f p).trans (F.hStar _ p)
  hEven f := (L.one _ F.hEven f true).trans (F.hEven _)
  curl f := by rw [L.one _ F.hEven,F.curl]

end Labels
end SectorGap.Tagged

#print axioms SectorGap.Tagged.Labels.read
#print axioms SectorGap.Tagged.Labels.detect
#print axioms SectorGap.Tagged.Labels.add
#print axioms SectorGap.Tagged.Labels.project
#print axioms SectorGap.Tagged.Labels.current
#print axioms SectorGap.Tagged.Labels.one
#print axioms SectorGap.Tagged.Labels.anchors
