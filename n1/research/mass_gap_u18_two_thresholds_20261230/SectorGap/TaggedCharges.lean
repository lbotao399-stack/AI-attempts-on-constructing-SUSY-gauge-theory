import SectorGap.TaggedSmear

/-!
# Operators (8) on the original compact complex tests

The point multiplet has already absorbed a phase. Undo it once on
each odd generator before applying the tagged catalogue. The mixed
class derivative then agrees with the original point derivative.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz

namespace SectorGap.Tagged

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def unturn (a : Fin 2 → Module.End ℂ V) (i : Fin 2) : Module.End ℂ V :=
  descentPhase⁻¹ • a i

theorem phase : descentPhase ≠ 0 := Complex.exp_ne_zero _

theorem restore (a : Fin 2 → Module.End ℂ V) :
    (fun i => descentPhase • unturn a i) = a := by
  funext i
  exact smul_inv_smul₀ phase _

theorem derivative (F : PointMultiplet Z.fields.susy V τ) :
    actualCommonClassDeriv (unturn F.Q) (unturn F.bar) = F.deriv := by
  funext i j
  apply LinearMap.ext
  intro v
  have h : (descentPhase * descentPhase) •
      ((unturn F.bar j * unturn F.Q i + unturn F.Q i * unturn F.bar j) v) =
      (2:ℂ) • F.deriv i j v := by
    have e := F.mixed i j v
    have a : descentPhase • unturn F.Q i = F.Q i := congrFun (restore F.Q) i
    have b : descentPhase • unturn F.bar j = F.bar j := congrFun (restore F.bar) j
    rw [← a,← b] at e
    simp only [LinearMap.smul_apply,map_smul,smul_smul,← smul_add] at e
    exact e
  rw [actualCommonClassDeriv,LinearMap.smul_apply,mul_smul,h,smul_smul]
  norm_num

namespace Labels
variable (L : Labels C)

include L in
theorem sample (f : SpaceTest) (hf : HasCompactSupport ⇑f) (p : Bool) (v : V) :
    (Z.fields.smear (p,v) f).act = C.readTest p f v := by
  have h := C.sample f hf p v
  rw [L.name] at h
  exact h.symm

include L in
theorem action (a : Fin 2 → Module.End ℂ V)
    (Q : Fin 2 → Module.End ℂ J.resolution.smooth)
    (law : ∀ f p i v, F.smear f p (a i v) =
      rotatedAction (Q i) (!p) (F.smear f (!p) v))
    (i : Fin 2) (p : Bool) (v : V) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    gradedDiff (Q i) (Z.fields.smear (p,v) f).act (Z.fields.parity (p,v)) =
      (Z.fields.smear (!p,unturn a i v) f).act := by
  rw [L.grade,L.sample f hf,L.sample f hf,unturn,LinearMap.smul_apply,map_smul]
  have e : C.readTest (!p) f (a i v) = rotatedAction (Q i) p (C.readTest p f v) := by
    simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
      law,Bool.not_not,map_add,map_smul]
  rw [e,rotatedAction,LinearMap.smul_apply,inv_smul_smul₀ phase]
  cases p <;> rfl

def operators : ActualOperators8Labels Z.fields where
  qLabel i v := (!v.1,unturn F.Q i v.2)
  barLabel i v := (!v.1,unturn F.bar i v.2)
  qParity i v := by rw [L.grade,L.grade]
  barParity i v := by rw [L.grade,L.grade]
  qIdentity i v := L.action F.Q Z.fields.susy.Q F.hQ i v.1 v.2
  barIdentity i v := L.action F.bar Z.fields.susy.bar F.hbar i v.1 v.2

abbrev space := ActualFaithfulFieldSpace Z.fields L.operators L.anchors

def equiv : L.space ≃ₗ[ℂ] V :=
  actualTaggedCommonEquiv Z L.operators L.anchors (R C) L.read L.grade L.part L.add L.project L.detect

abbrev points := actualFaithfulPointMultiplet Z.fields L.operators L.anchors

abbrev faithful := actualFaithfulChart Z L.operators L.anchors
  (ActualFreeLabelClosure.fromTagged Z.fields L.grade (R C) L.read)

theorem smear (f : OriginalRealCompactTest) (p : Bool) (v : L.space) :
    L.points.smear f p v = F.smear (Tagged.test C f) p (L.equiv v) :=
  (actualTaggedCommonEquiv_smear Z L.operators L.anchors (R C) L.read L.grade L.part L.add
    L.project L.detect f p v).trans (L.read f p (L.equiv v)).symm

theorem Q (i : Fin 2) (v : L.space) :
    L.equiv (L.points.Q i v) = F.Q i (L.equiv v) := by
  have h := actualTaggedCommonEquiv_Q Z L.operators L.anchors (R C) L.read L.grade L.part L.add
    L.project L.detect (unturn F.Q) (fun _ _ _ => rfl) i v
  rw [show descentPhase • unturn F.Q i = F.Q i from congrFun (restore F.Q) i] at h
  exact h

theorem bar (i : Fin 2) (v : L.space) :
    L.equiv (L.points.bar i v) = F.bar i (L.equiv v) := by
  have h := actualTaggedCommonEquiv_bar Z L.operators L.anchors (R C) L.read L.grade L.part L.add
    L.project L.detect (unturn F.bar) (fun _ _ _ => rfl) i v
  rw [show descentPhase • unturn F.bar i = F.bar i from congrFun (restore F.bar) i] at h
  exact h

theorem deriv (i j : Fin 2) (v : L.space) :
    L.equiv (L.points.deriv i j v) = F.deriv i j (L.equiv v) := by
  have h := actualTaggedCommonEquiv_deriv Z L.operators L.anchors (R C) L.read L.grade L.part L.add
    L.project L.detect (unturn F.Q) (unturn F.bar) (fun _ _ _ => rfl) (fun _ _ _ => rfl) i j v
  rw [derivative] at h
  exact h

theorem current_label (i j : Fin 2) : L.equiv (L.points.J i j) = F.J i j :=
  actualTaggedCommonEquiv_J Z L.operators L.anchors (R C) L.read L.grade L.part L.add
    L.project L.detect F.J (fun _ _ => rfl) L.current i j

end Labels
end SectorGap.Tagged

#print axioms SectorGap.Tagged.restore
#print axioms SectorGap.Tagged.derivative
#print axioms SectorGap.Tagged.Labels.sample
#print axioms SectorGap.Tagged.Labels.action
#print axioms SectorGap.Tagged.Labels.operators
#print axioms SectorGap.Tagged.Labels.equiv
#print axioms SectorGap.Tagged.Labels.smear
#print axioms SectorGap.Tagged.Labels.Q
#print axioms SectorGap.Tagged.Labels.bar
#print axioms SectorGap.Tagged.Labels.deriv
#print axioms SectorGap.Tagged.Labels.current_label
