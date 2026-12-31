import SectorGap.Magnetic
import SectorGap.PriceFloor

/-!
# Finite moments at one gauge parameter for the magnetic pair

The two insertions, their A contact terms and the marked spin projection
are the ones at (i,N). No transfer is made of those data between
different bare couplings. The sign-changing integrand is retained.
-/

noncomputable section
open MeasureTheory Filter GoT LatticeGap LatticeGap.Xi LatticeDag
open XuGap.ActualFiniteSU2OverlapU01

namespace SectorGap.MomentTest

variable {P : Programme} (X : Auxiliary P)

def exponent (i N : ℕ) := Gauge.subtraction (X.size N) (P.tr.β i N)

theorem price (i N : ℕ) :
    1 ≤ Real.exp (-exponent X i N) * partition X i N ∧
    Real.exp (-exponent X i N) * partition X i N ≤ 2 :=
  Gauge.compensation (X.lattice N) (P.tr.β i N)

theorem absolute :
    Covered X ↔ ∃ b > 0, Window.Cover
      (fun i N => b ≤ Real.exp (-exponent X i N) * inserted X i N) :=
  Window.absolute (Z := partition X) (A := inserted X) (w := exponent X)
    zero_lt_one zero_lt_two (Eventually.of_forall fun i => Eventually.of_forall (price X i))

theorem good (i N : ℕ) (f : Test) :
    X.plus i N f ∈ Compact.Good (X.size N) := by
  let c := LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f)
  let A (y : Site (2 * X.size N)) := fun U : Config (X.size N) =>
    Magnetic.polyAt (P.tr.a N) U y plusRaw
  have e : X.plus i N f =
      (X.Z i N : ℂ) • (∑ y, (P.tr.a N ^ 4 : ℂ) • f (X.pos N y) • A y) -
        (fun _ => algebraMap ℂ (Obs (X.size N)) c) := by
    funext U
    simp [Auxiliary.plus,c,A,Finset.sum_apply]
  rw [e]
  refine (Compact.Good _).sub_mem ?_ (Compact.good_const _)
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Periodic.good_poly _ y _)))

def marked (i N : ℕ) : Config (X.size N) → ℝ :=
  Gauge.base (X.plus i N X.f * X.plus i N X.g)

theorem marked_integrable (i N : ℕ) :
    Integrable (marked X i N) (linkMeasure (X.size N)) :=
  Gauge.base_integrable (Compact.good_mul (good X i N X.f) (good X i N X.g))

theorem exact_pair (i N : ℕ) :
    (Gauge.tilt (X.size N) (P.tr.β i N)).actual (linkMeasure (X.size N)) (marked X i N) =
      inserted X i N :=
  Gauge.reference (Compact.good_mul (good X i N X.f) (good X i N X.g)) _

/-- The test uses three finite lists of moments, unmarked, marked
and absolute marked. It uses no ratio or target magnetic integral. -/
def TestAt (b : ℝ) (i N : ℕ) : Prop :=
  let d := Gauge.tilt (X.size N) (P.tr.β i N)
  let l := linkMeasure (X.size N)
  ∃ r ∈ Set.Ioc (0:ℝ) 1,
    b * d.series l (Gauge.neutral (X.size N)) r ≤ d.discount l (marked X i N) r

theorem integral_iff (b : ℝ) (i N : ℕ) : TestAt X b i N ↔
    ∃ r ∈ Set.Ioc (0:ℝ) 1, b * (Gauge.tilt (X.size N) (P.tr.β i N)).moment
      (linkMeasure (X.size N)) (Gauge.neutral (X.size N)) r ≤
      (Gauge.tilt (X.size N) (P.tr.β i N)).lower (linkMeasure (X.size N)) (marked X i N) r := by
  simp only [TestAt,ExpCut.Tilt.series_eq _ (Gauge.neutral_integrable _),
    ExpCut.Tilt.discount_eq _ (marked_integrable X i N)]

theorem witness {c : ℝ} (hc : 0 < c) {i N : ℕ} (h : c * partition X i N ≤ inserted X i N) :
    TestAt X (c/2) i N := by
  let D := Gauge.tilt (X.size N) (P.tr.β i N)
  rw [integral_iff]
  refine D.witness (Gauge.neutral_integrable _) (Gauge.neutral_pos (X.lattice N)) ?_
    (marked_integrable X i N) hc ?_
  · unfold D
    rw [Gauge.normalizer]
    exact magnetic X i N
  · unfold D
    rw [Gauge.normalizer,exact_pair]
    exact h

theorem sound {b : ℝ} (hb : 0 < b) {i N : ℕ} (h : TestAt X b i N) :
    b/2 * partition X i N ≤ inserted X i N := by
  obtain ⟨r,hr,h⟩ := (integral_iff X b i N).mp h
  have k := (Gauge.tilt (X.size N) (P.tr.β i N)).sound
    (Gauge.neutral_integrable _) (Gauge.neutral_pos (X.lattice N))
    (marked_integrable X i N) hb hr h
  rw [Gauge.normalizer,exact_pair] at k
  exact k

def Moments : Prop := ∃ b > 0, Window.Cover (TestAt X b)

theorem iff_covered : Moments X ↔ Covered X := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b/2,half_pos hb,h.mono (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => sound X hb)⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c/2,half_pos hc,h.mono (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => witness X hc)⟩

end SectorGap.MomentTest

#print axioms SectorGap.MomentTest.price
#print axioms SectorGap.MomentTest.absolute
#print axioms SectorGap.MomentTest.good
#print axioms SectorGap.MomentTest.marked_integrable
#print axioms SectorGap.MomentTest.exact_pair
#print axioms SectorGap.MomentTest.integral_iff
#print axioms SectorGap.MomentTest.witness
#print axioms SectorGap.MomentTest.sound
#print axioms SectorGap.MomentTest.iff_covered
