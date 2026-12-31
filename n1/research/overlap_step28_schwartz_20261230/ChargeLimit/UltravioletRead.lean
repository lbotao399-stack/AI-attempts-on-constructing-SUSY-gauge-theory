import ChargeLimit.UltravioletMesh
import ChargeLimit.LatticeShort

/-! Pull the short-distance dilation out of the two profiles, keeping
the actual finite expectation at its original parameters and sites. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

def profile (g : Test) := packetTest (twoSlots (reflect g) g)
def point (L : Regulators) (n : ℕ) (x : Fin 2 → Lattice (L.N n)) :=
  expectation (L.β n) L.c (Finite.letters (L.Z n) pairLabels x)

lemma profile_apply (g : Test) (x : Points 2) :
    profile g x = reflect g (x 0) * g (x 1) := by
  change (∏ i, twoSlots (reflect g) g i (x i)) = _
  rw [Fin.prod_univ_two]
  rfl

lemma profile_scale (hr : 0 < r) (g : Test) (a : ℝ) (x : Fin 2 → Lattice N) :
    packetTest (twoSlots (dilate r (reflect g)) (dilate r g)) (sample a x) =
      profile g (sample (a/r) x) := by
  rw [sample_scale,profile_apply]
  change (∏ i, twoSlots (dilate r (reflect g)) (dilate r g) i (sample a x i)) = _
  rw [Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (dilate_apply hr (reflect g) _) (dilate_apply hr g _)

lemma finite_read (L : Regulators) (n : ℕ) (hr : 0 < r) (g : Test) :
    (L.finiteTable n).euclideanPair (dilate r (reflect g)) (dilate r g) =
      (r:ℂ)^8 * Cubes.sum (L.a n / r) (fun x =>
        profile g (sample (L.a n / r) x) * point L n x) := by
  rw [show (8:ℕ) = 4 * 2 from rfl,← volume_scale hr]
  unfold Data.euclideanPair Regulators.finiteTable Regulators.correlation latticeCorrelation
    Cubes.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← profile_scale hr,mul_assoc]
  rfl

end ChargeLimit.Ultraviolet
