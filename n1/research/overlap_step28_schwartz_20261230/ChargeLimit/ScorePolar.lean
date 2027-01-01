import ChargeLimit.ScoreNeedle
import ChargeLimit.TreeMinimum
import ChargeLimit.WhitneyBilinear

/-! The contraction of mixed color insertions counts each active plane once. On minimizing velocities a fine strike induces the coarse force. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

open Whitney (pairFaces minimizing)

def pairing (D H : Links (N*2)) :=
  ∑ p ∈ Force.faces N, ∑ b, flux D p b * flux H p b

lemma polar (D H : Links (N*2)) :
    2 * pairing D H = ∑ a, pairFaces (curl (D a)) (curl (H a)) := by
  have hc (p : Force.Face N) :
      lengthSq (flux (D-H) p) = lengthSq (flux D p) + lengthSq (flux H p) -
        2 * ∑ b, flux D p b * flux H p b := by
    simp only [lengthSq,flux,Pi.sub_apply,Whitney.curl_sub,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have ht := total (D-H)
  simp only [hc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hd : kinetic (D-H) = kinetic D + kinetic H -
      2 * ∑ a, pairFaces (curl (D a)) (curl (H a)) := by
    simp only [kinetic,Pi.sub_apply,Whitney.energy,Whitney.curl_sub,Whitney.subtract,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hd] at ht
  unfold pairing
  linarith only [ht,total D,total H]

lemma pulse_pair (D : Links (N*2)) (l : Edge (N*2)) (a : Fin 3) :
    2 * pairing D (pulse l a) = Whitney.wilson (D a) (needle l) := by
  rw [polar,Finset.sum_eq_single a]
  · simp [pulse,Whitney.wilson]
  · intro b _ hb
    simp [pulse,hb,Whitney.curl,Whitney.diff,pairFaces,Whitney.dot]
  simp

theorem schur_force (hd : Aligned D A) (r : Bool) (e : Edge N) (a : Fin 3) :
    2 * pairing D (pulse (spot r e) a) = Whitney.induced (A a) (needle e) := by
  have he := Whitney.normal (A a) (Whitney.difference (restrict_needle r e))
  rw [Whitney.sub_right] at he
  rw [pulse_pair,Whitney.wilson,hd a]
  exact sub_eq_zero.mp he

end ChargeLimit.Tree
