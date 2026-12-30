import SectorGap.TaggedCall

/-!
# Discharging the tagged inputs on the physical chart

The star and plus slots are measured on every original compact test.
Transport the two physical circles, derive decay on the quotient and
pass to all fixed pairs of raw windows before calling the terminal.
-/

noncomputable section
open GoT GoT.Ward XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace SectorGap.Continuum
open CompactChart

variable {T : Theory} (A : Continuum T) (h : SYM T) {q : ℂ} {V : T.L}

theorem original_chiral (hq : q ≠ 0) (e : T.star V = q • T.φb) (f : OriginalRealCompactTest) :
    (A.M.Z.fields.smear (tag T V) f.val).act = ((A.labels h hq).anchors.fz f).scalar := by
  let C := Units.chart hq (chart A.M h)
  let t := Tagged.test C f
  exact ((A.labels h hq).read f false (lab T (T.star V) 0)).symm.trans
    ((A.smear_slot h (T.star V) t).symm.trans (A.chiral h hq e t))

theorem original_plus (hq : q ≠ 0) (e : T.star V = q • T.φb) (f : OriginalRealCompactTest) :
    (A.M.Z.fields.smear (false,lab T V 0) f.val).act = ((A.labels h hq).anchors.fz f).scalarStar := by
  let C := Units.chart hq (chart A.M h)
  let t := Tagged.test C f
  exact ((A.labels h hq).read f false (lab T V 0)).symm.trans
    ((A.smear_slot h V t).symm.trans (A.plus h hq e t))

set_option maxHeartbeats 2600000 in
theorem bundle (hq : q ≠ 0) (e : T.star V = q • T.φb)
    (c : PhysicalCircles (Units.chart hq (chart A.M h)) (A.reading V))
    (nz : A.reading V ≠ 0) :
    Nonempty (Tagged.Bundle A.M.Z (tag T V) (false,lab T V 0) (A.reading V)) := by
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  obtain ⟨cap⟩ := A.Fr.B.has_cap
  let L := A.labels h hq
  let Y := Units.lorentz hq (lorentz A.M h A.Fr)
  let P := Units.parity hq (parity A.M h A.Fr)
  have eq := actualTaggedCommonEquiv_smear A.M.Z L.operators L.anchors
    (Tagged.R (Units.chart hq (chart A.M h))) L.read L.grade L.part L.add L.project L.detect
  let Q := nativeE4ActualSourcePacket A.M.Z L.operators L.anchors
    (ActualFreeLabelClosure.fromTagged A.M.Z.fields L.grade
      (Tagged.R (Units.chart hq (chart A.M h))) L.read)
    L.equiv eq (WardProof.FieldsModel.st h) (A.conjugate h) L.grade
  have circle := L.circles c
  have norm := A.original_normalized h hq
  have decay := odd_curl_decay L.faithful A.Fr.B (L.lorentz Y).current
    cap norm.real nz Q.ward circle
  exact ⟨⟨TestSupport.Compact,Units.multiplet hq (fields A.M h),Units.chart hq (chart A.M h),
    L,WardProof.FieldsModel.st h,A.conjugate h,A.measured_ward h hq,A.Fr.B,Y,P,cap,circle,
    fun z => odd_shell_of_decay (L.points.right_odd z) (decay z).1,
    fun z => odd_shell_of_decay (L.points.left_odd z) (decay z).2,
    A.original_chiral h hq e,A.original_plus h hq e⟩⟩

theorem original_return (hq : q ≠ 0) (e : T.star V = q • T.φb)
    (c : PhysicalCircles (Units.chart hq (chart A.M h)) (A.reading V))
    (nz : A.reading V ≠ 0) :
    Nonempty (Tagged.Bundle A.M.Z (tag T V) (false,lab T V 0) (A.reading V)) ∧
      ∃ d, Terminal A.M.Z d := by
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  obtain ⟨u⟩ := A.bundle h hq e c nz
  obtain ⟨G,g⟩ := A.registered
  obtain ⟨b⟩ := Tagged.on_registry g u
  have val : G.scalar (tag T V) = A.reading V := by
    rw [reading,g,G.sameVacuum]
    exact G.sameScalar _
  obtain ⟨d,out⟩ := Tagged.call G b (by rw [val]; exact nz)
  exact ⟨⟨u⟩,d,by rw [g]; exact out⟩

end SectorGap.Continuum

#print axioms SectorGap.Continuum.original_chiral
#print axioms SectorGap.Continuum.original_plus
#print axioms SectorGap.Continuum.bundle
#print axioms SectorGap.Continuum.original_return
