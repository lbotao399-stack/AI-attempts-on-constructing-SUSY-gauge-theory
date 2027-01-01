import SectorGap.TaggedSource

/-!
# Invoke the native terminal with the literal point scalar

Using the measured two-point response t, the proof supplies the
nonzero hypothesis by the square of the same point reading. The
argument never infers it from a sign chosen in the second chart.
-/

noncomputable section
open GoT GoT.Ward XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap
open CompactChart

variable {T : Theory} (h : SYM T) (A : Continuum T)

/-- The physical normalization on the very sector and calculus
used for both spectral conclusions. -/
def PhysicalSource (V : T.L) (q u t : ℂ) : Prop :=
  ∃ hq : q ≠ 0,
    T.star V = q • T.φb ∧
    (chart A.M h).label false (q • A.M.s) = Continuum.tag T V ∧
    PointSignal A (T.star V) u ∧
    A.reading V = u ∧ A.reading V ^ 2 = t ∧ 0 < t.re ∧ A.reading V ≠ 0 ∧
    ScalarSource (Units.chart hq (chart A.M h)) (q • A.M.s) A.M.one ∧
    (Units.chart hq (chart A.M h)).mean (q • A.M.s) = A.reading V ∧
    (∀ f : TestSupport.Compact,
      (A.M.Z.fields.smear (Continuum.tag T V) f.val.val).act =
        ((Units.multiplet hq (fields A.M h)).fz f).scalar) ∧
    A.M.Z.fields.conjugate (false,lab T V 0) = Continuum.tag T V ∧
    (∀ f : TestSupport.Compact,
      (A.M.Z.fields.smear (false,lab T V 0) f.val.val).act =
        ((Units.multiplet hq (fields A.M h)).fz f).scalarStar) ∧
    ActualNormalizedChart (Units.chart hq (chart A.M h)) 2 (A.scaled_packet h hq).E1.dagger ∧
    PhysicalCircles (Units.chart hq (chart A.M h)) (A.reading V) ∧
    (∀ z : WeylPair, OriginalE4OddShellBound851 (Units.chart hq (chart A.M h))
      ((Units.multiplet hq (fields A.M h)).rightHook.currentCurl z)) ∧
    (∀ z : WeylPair, OriginalE4OddShellBound851 (Units.chart hq (chart A.M h))
      ((Units.multiplet hq (fields A.M h)).leftHook.currentCurl z)) ∧
    Nonempty (Tagged.Bundle A.M.Z (Continuum.tag T V) (false,lab T V 0) (A.reading V))

/-- The response identifies a nonzero point read on the original
Hilbert space. Neither the conversion of units nor a choice of
square root is an extra nonvanishing hypothesis. -/
theorem from_square {u t q : ℂ} (sq : u^2 = t) (pos : 0 < t.re)
    {m : ℂ} (val : q * m = u) : q ≠ 0 ∧ u ≠ 0 := by
  have nz : u ≠ 0 := by
    intro e
    rw [← sq,e] at pos
    simp at pos
  exact ⟨fun e => nz (by rw [← val,e,zero_mul]),nz⟩

set_option maxHeartbeats 2000000 in
theorem Continuum.on_reading (A : Continuum T) (h : SYM T)
    {V : T.L} {u t q : ℂ} (e : T.star V = q • T.φb)
    (g : q * (chart A.M h).mean A.M.s = u) (sq : u^2 = t) (pos : 0 < t.re) :
    PhysicalSource h A V q u t ∧ ∃ d, NativeWitness h A d := by
  obtain ⟨hq,_⟩ := from_square sq pos g
  have point := A.point_star h e g
  have at0 : A.reading V = u := point 0
  have square : A.reading V ^ 2 = t := by rw [at0,sq]
  have nz : A.reading V ≠ 0 := by
    intro zero
    rw [← square,zero] at pos
    simp at pos
  let C := Units.chart hq (chart A.M h)
  have mean : C.mean (q • A.M.s) = A.reading V := by
    rw [map_smul,smul_eq_mul,at0]
    exact g
  have circle : PhysicalCircles C (A.reading V) := by
    rw [at0,← g]
    exact Units.circles hq (A.compact_circles h)
  have norm := A.scaled_normalization h hq
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  obtain ⟨cap⟩ := A.Fr.B.has_cap
  let F := Units.multiplet hq (fields A.M h)
  let Q := A.scaled_packet h hq
  have step := odd_curl_decay C A.Fr.B (Units.lorentz hq (lorentz A.M h A.Fr)).current
    cap norm.real nz Q.ward circle
  have right (z : WeylPair) : OriginalE4OddShellBound851 C (F.rightHook.currentCurl z) :=
    odd_shell_of_decay (F.right_odd z) (step z).1
  have left (z : WeylPair) : OriginalE4OddShellBound851 C (F.leftHook.currentCurl z) :=
    odd_shell_of_decay (F.left_odd z) (step z).2
  obtain ⟨u₀,d,hd,hg,hq₀,hp,cut,r,support⟩ := A.original_return h hq e circle nz
  refine ⟨⟨hq,e,A.tag_label h e,point,at0,square,pos,nz,Units.source hq (A.source h),
    mean,A.chiral h hq e,A.star_name h V,A.plus h hq e,norm,circle,right,left,u₀⟩,?_⟩
  have decay := nativeE4OddToDirectPoint C (A.stressIndex h) Q.E1
    (fun z => (step z).1) (fun z => (step z).2)
  rw [A.M.vacuum] at cut
  exact ⟨d,A.normalized h,decay,same_threshold h A.M hd r support,hg,
    hq₀,hp,cut,r,support,scalar_pin h A⟩

end SectorGap

#print axioms SectorGap.from_square
#print axioms SectorGap.Continuum.on_reading
