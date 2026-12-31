import ChargeLimit.BornTable
import ChargeLimit.CloverColumns
import ChargeLimit.EuclideanEstimates
import ChargeLimit.WardMixed

/-! A single fixed spectator, spin and compact ordered pair suffice
to read the ratio of the currents, if the second reading is nonzero. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}

def spectator : Paper.Field := .strength 0 1 1

def profile (g : Test) (s : ℝ) : 𝓢(Points 2,ℂ) :=
  packetTest (twoSlots (dilate s (reflect g)) (dilate s g))

def measurement (D : Data) (z y : ℂ) (q : 𝓢(Points 2,ℂ)) :=
  divergenceTest D (euclideanRows z y) 0 (LatticeWard.first spectator) q

def Witness (D : Data) (q : 𝓢(Points 2,ℂ)) :=
  TimeOrdered q ∧ measurement D 0 1 q ≠ 0

lemma profile_order (hg : Free.Probe g) {s : ℝ} (hs : 0 < s) :
    TimeOrdered (profile g s) := (scaled_order hg.toBefore hs).ordered2

def reading (D : Data) (g : Test) (s : ℝ) (μ : Fin 4) (d : Paper.Field) :=
  D.get (append (LatticeWard.first spectator) d)
    (packetTest (twoSlots (dilate s (reflect g)) (partialTest (dilate s g) μ)))

lemma measured (hg : Free.Probe g) (D : Data) (z y : ℂ) {s : ℝ} (hs : 0 < s) :
    measurement D z y (profile g s) =
      ∑ μ, ∑ d, euclideanRows z y μ 0 d * reading D g s μ d := by
  have ho := scaled_order hg.toBefore hs
  simp only [measurement,divergenceTest,profile,reading,gradient_last ho.left ho.right]

lemma linear (D : Data) (z y : ℂ) (q : 𝓢(Points 2,ℂ)) :
    measurement D z y q =
      z * measurement D 1 0 q + y * measurement D 0 1 q := by
  simp only [measurement,divergenceTest,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Clover.split_euclidean z y]
  ring

end ChargeLimit.Born
