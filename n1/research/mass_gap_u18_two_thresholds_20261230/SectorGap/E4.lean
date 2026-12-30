import SectorGap.MeasuredCircle
import SectorGap.CompactCircle
import SectorGap.Registered
import XuGap.OddCurlFromCircles

/-!
# Apply E4 on the normalized compact chart

The tensor label is the even copy of the physical tensor reading. In
particular, neither its reality nor its representation is an input.
All objects, including the conjugation of the labels, belong to one
fixed model of the selected sector.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Ward XuGap XuGap.NativeSchwartz

namespace SectorGap
open CompactChart

variable {T : Theory}

namespace Continuum

variable (A : Continuum T) (h : SYM T)

def stressIndex (p : TripleIndex) : Bool × Lab T :=
  (false,stressReading (fields A.M h) 2 Complex.I p)

def packet : NativeE4SourcePacket (chart A.M h) (A.stressIndex h) where
  E1 := {
    dagger := WardProof.FieldsModel.st h
    law := dagger A.M h
    test := by
      intro p f hf
      let C := chart A.M h
      let w := stressReading (fields A.M h) 2 Complex.I p
      have odd : C.readTest true f w = 0 := by
        change (fields A.M h).smear (C.test f).1 true w +
          Complex.I • (fields A.M h).smear (C.test f).2 true w = 0
        dsimp only [w]
        rw [stress_even, stress_even, smul_zero, add_zero]
      rw [odd,add_zero]
      have k := C.sample f hf false w
      change _ = (A.M.Z.fields.smear (A.M.C.label false w) f).act at k
      rw [A.M.label] at k
      exact k
    real := fun p => (A.conjugate h false _).trans
      (congrArg (Prod.mk false) (nativeE1_fieldReal (dagger A.M h) p)) }
  ward := ward_of_tests (C := chart A.M h)
    (covered_of_labels (by rintro ⟨p,v⟩; exact ⟨(p,v),A.M.label p v⟩)) (A.parity_of_test h)

theorem normalized : ActualNormalizedChart (chart A.M h) 2 (A.packet h).E1.dagger :=
  actualNormalizedChart_of_stress (chart A.M h) (by norm_num : (2:ℝ) ≠ 0)
    (real_tests A.M h) (all_tests A.M h) (names A.M h)
    (parity A.M h A.Fr).label (dagger A.M h) (A.stress h)

end Continuum

/-- The native E4 output, including the very cutoff used on the
reconstructed Hilbert space. No exterior matching or net data enter. -/
structure NativeWitness (h : SYM T) (A : Continuum T) (e : ℝ) : Prop where
  normalized : ActualNormalizedChart (chart A.M h) 2 (A.packet h).E1.dagger
  decay : OriginalD6PointDecay A.M.Z (A.stressIndex h)
  physical : PhysicalGap T e
  energy : A.M.Z.fields.susy.P 0 A.M.Z.fields.vacuum = 0
  charges : ∀ i, A.M.Z.fields.susy.Q i A.M.Z.fields.vacuum = 0 ∧
    A.M.Z.fields.susy.bar i A.M.Z.fields.vacuum = 0
  hp : A.M.J.HP e = 0
  cut : ∀ v : T.H, A.M.J.cut e v = ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H)
  range : LinearMap.range (A.M.J.cut e).toLinearMap =
    Submodule.span ℂ ({(A.M.Z.fields.vacuum : T.H)} : Set T.H)
  support : ∀ p ∈ jointSupport A.M.J.μ, p = 0 ∨
    (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)
  pin : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb ∧
    ∀ z, Value T z → c * (chart A.M h).mean A.M.s = conj z

/-- The conclusion of the registered H1 theorem, retaining its actual
threshold. The source comparison in verify.py checks every conjunct. -/
def Terminal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) (e : ℝ) : Prop :=
    0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)

theorem NativeWitness.terminal {h : SYM T} {A : Continuum T} {e : ℝ}
    (a : NativeWitness h A e) : Terminal A.M.Z e := by
  refine ⟨a.physical.positive, a.energy, a.charges, a.hp, ?_, a.range, a.support⟩
  intro v
  rw [A.M.vacuum]
  exact a.cut v

set_option maxHeartbeats 1600000 in
theorem Continuum.native (A : Continuum T) (h : SYM T) : ∃ e, NativeWitness h A e := by
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  obtain ⟨cap⟩ := A.Fr.B.has_cap
  have hv : (chart A.M h).mean A.M.s ≠ 0 := by
    intro e
    change A.M.C.mean A.M.s = 0 at e
    exact A.W.X.nonzero (by simp [e])
  obtain ⟨decay,e,he,hp,r,s⟩ :=
    NativeE4SourcePacket.terminal_of_circles (chart A.M h)
      (parity A.M h A.Fr) (A.packet h) (A.normalized h) cap hv (A.compact_circles h)
  have support : ∀ p ∈ jointSupport A.M.J.μ, p = 0 ∨
      (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) :=
    fun p k => (s p k).imp_right fun m => ⟨(norm_nonneg _).trans (A.M.J.support_future p k),m⟩
  refine ⟨e,A.normalized h,decay,same_threshold h A.M he r support,A.M.Z.ground_energy,
    A.M.Z.vacuum_susy,hp,?_,r,support,scalar_pin h A⟩
  intro v
  rw [A.M.J.cut_kernel he.le v (by rw [hp]; rfl),
    A.M.J.vacuum_projection _ A.M.Z.fields.normalized A.M.Z.ground A.M.Z.unique,A.M.vacuum]

/-- The independent registered theorem can also be applied to this
same model given the extra measurements. Compare the projections,
without asserting equality of the numerical thresholds. -/
theorem compare_registered {h : SYM T} {A : Continuum T} {e : ℝ}
    (a : NativeWitness h A e) (ready : Ready T → Nonempty (Inputs h A))
    (m : Measured T ∨ Ready T) :
    ∃ r, Witness h A r ∧ ∀ v, A.M.J.cut e v = A.M.J.cut r v := by
  obtain ⟨d⟩ := ready (m.elim Measured.ready id)
  obtain ⟨r,b⟩ := registered h A d
  exact ⟨r,b,fun v => (a.cut v).trans (b.cut v).symm⟩

end SectorGap

#print axioms SectorGap.Continuum.packet
#print axioms SectorGap.Continuum.normalized
#print axioms SectorGap.Continuum.native
#print axioms SectorGap.compare_registered

#print axioms SectorGap.NativeWitness.terminal
