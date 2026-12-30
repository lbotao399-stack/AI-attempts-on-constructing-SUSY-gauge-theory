import PhysicalSector.CompactDetection
import PhysicalSector.Canonical

/-! The full test-surjectivity clause of H1 is for compact real
smearings. Restrict only the indexing family of the multiplet. The
continuum fields themselves still take all Schwartz functions. -/
noncomputable section
open GoT GoT.Ward XuGap
open scoped ComplexConjugate Classical
namespace PhysicalSector

variable {T : Theory} (M : Model T) (h : SYM T)

def compact_fields (M : Model T) (h : SYM T) :
    PointMultiplet M.Z.fields.susy (Lab T) {f : RealTest // HasCompactSupport ⇑f.1} where
  fz f := M.F.fz f.1
  cX := M.F.cX
  common f := M.F.common f.1
  smear f := M.F.smear f.1
  detects a := compact_detects M h fun f hf => a ⟨f, hf⟩
  Q := M.F.Q
  bar := M.F.bar
  deriv := M.F.deriv
  hQ f := M.F.hQ f.1
  hbar f := M.F.hbar f.1
  hd f := M.F.hd f.1
  J := M.F.J
  X := M.F.X
  Xstar := M.F.Xstar
  Bstar := M.F.Bstar
  hJ f := M.F.hJ f.1
  hX f := M.F.hX f.1
  hStar f := M.F.hStar f.1
  hEven f := M.F.hEven f.1
  curl f := M.F.curl f.1

def compact_chart (M : Model T) (h : SYM T) : MultipletChart M.Z (compact_fields M h) where
  test f :=
    if c : HasCompactSupport ⇑f then
      (⟨(M.C.test f).1, (test_support M f c).1⟩, ⟨(M.C.test f).2, (test_support M f c).2⟩)
    else
      (⟨⟨0, by simp⟩, by simp [HasCompactSupport, tsupport]⟩, ⟨⟨0, by simp⟩, by simp [HasCompactSupport, tsupport]⟩)
  label := M.C.label
  sample f c p v := by
    rw [dif_pos c]
    exact M.C.sample f c p v

theorem compact_test (f : Test) (c : HasCompactSupport ⇑f) :
    ((compact_chart M h).test f).1.1 = (M.C.test f).1 ∧
    ((compact_chart M h).test f).2.1 = (M.C.test f).2 := by
  simp only [compact_chart, dif_pos c, and_self]

theorem compact_all : (compact_chart M h).allTests := by
  intro i
  refine ⟨i.1.1, i.2, i.1.2, Subtype.ext ?_⟩
  rw [(compact_test M h _ i.2).1]
  refine Subtype.ext ?_
  ext x
  rw [(test_components M i.1.1 x).1]
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (i.1.2 x)])

theorem compact_real (k : M.C.realTests) : (compact_chart M h).realTests := by
  intro f c a p v
  change M.F.smear ((compact_chart M h).test f).2.1 p v = 0
  rw [(compact_test M h f c).2]
  exact k f c a p v

theorem compact_read (p : Bool) (f : Test) (c : HasCompactSupport ⇑f) :
    (compact_chart M h).readTest p f = M.C.readTest p f := by
  refine LinearMap.ext fun v => ?_
  exact ((compact_chart M h).sample f c p v).trans (M.C.sample f c p v).symm

theorem compact_labels : (compact_chart M h).exhausts := by
  intro i
  obtain ⟨v, e⟩ := exhausts M i
  refine ⟨v, fun f c => ?_⟩
  rw [compact_read M h _ f c]
  exact e f c

theorem compact_same :
    (compact_chart M h).mean = M.C.mean ∧ (compact_chart M h).full = M.C.full ∧
    (compact_chart M h).label = M.C.label ∧ (compact_fields M h).J = M.F.J ∧
    (compact_fields M h).Q = M.F.Q ∧ (compact_fields M h).bar = M.F.bar ∧
    (compact_fields M h).deriv = M.F.deriv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms PhysicalSector.compact_fields
#print axioms PhysicalSector.compact_chart
#print axioms PhysicalSector.compact_test
#print axioms PhysicalSector.compact_all
#print axioms PhysicalSector.compact_real
#print axioms PhysicalSector.compact_read
#print axioms PhysicalSector.compact_labels
#print axioms PhysicalSector.compact_same
end PhysicalSector
