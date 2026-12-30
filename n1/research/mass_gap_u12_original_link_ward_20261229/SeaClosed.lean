import XuGap.SeaScan
import XuGap.SeaGrid
import Mathlib.Topology.Instances.Matrix

/-!
# Determinantal tests of the whole physical grid

Membership of a closed interval is tested by projection of a closed
set with a compact second coordinate. No choice of an ordered list
of eigenvalues or continuous spectral basis is needed.
-/

noncomputable section
open scoped Matrix
open MeasureTheory Finset
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def active (H : Heights A) := H.points.filter (fun x => H.P x ≠ 0)

theorem active_iff (H : Heights A) (x : ℝ) :
    x ∈ active H ↔ (level A x).det = 0 := by
  rw [active,mem_filter]
  constructor
  · rintro ⟨_,hp⟩
    by_contra hn
    have h := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    exact hp (h.mul_left_cancel (by rw [(H.fibre x).right,mul_zero]))
  · intro hd
    have hp : H.P x ≠ 0 := by
      intro hz
      obtain ⟨G,h,_⟩ := (H.fibre x).witness
      rw [hz,sub_zero] at h
      have e := congrArg Matrix.det h
      rw [Matrix.det_one,Matrix.det_mul,hd,zero_mul] at e
      exact one_ne_zero e
    have hx : x ∈ H.points := by
      by_contra hn
      exact hp (H.outside _ hn)
    exact ⟨hx,hp⟩

def roots (a b : ℝ) : Set (Matrix I I ℂ) :=
  {M | ∃ x, (level M x).det = 0 ∧ a ≤ x ∧ x ≤ b}

theorem roots_closed (a b : ℝ) : IsClosed (roots (I := I) a b) := by
  let K := Set.Icc a b
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun q : Matrix I I ℂ × K => (level q.1 q.2.val).det
  have hf : Continuous f :=
    (continuous_fst.sub ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd)).smul continuous_const)).matrix_det
  have e : roots (I := I) a b = Prod.fst '' {q | f q = 0} := by
    ext M
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(M,⟨x,h⟩),hx,rfl⟩
    · rintro ⟨⟨B,y⟩,hy,rfl⟩
      exact ⟨y.val,hy,y.property⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hf continuous_const)

scoped instance matrixEvents (I : Type) : MeasurableSpace (Matrix I I ℂ) := borel _

scoped instance matrixBorel (I : Type) : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {B : Ω → Matrix I I ℂ}

theorem active_scan (H : ∀ z, Heights (B z)) (hb : Measurable B) :
    Scan (fun z => active (H z)) where
  range z x hx := (H z).range x (mem_filter.mp hx).1
  hit a b := by
    simp only [active_iff]
    exact (roots_closed (I := I) a b).measurableSet.preimage hb

#print axioms XuGap.Measured.Sea.active
#print axioms XuGap.Measured.Sea.active_iff
#print axioms XuGap.Measured.Sea.roots
#print axioms XuGap.Measured.Sea.roots_closed
#print axioms XuGap.Measured.Sea.matrixEvents
#print axioms XuGap.Measured.Sea.matrixBorel
#print axioms XuGap.Measured.Sea.active_scan

end XuGap.Measured.Sea
