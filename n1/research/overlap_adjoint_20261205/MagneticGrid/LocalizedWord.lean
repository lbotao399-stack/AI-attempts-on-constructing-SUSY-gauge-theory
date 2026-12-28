import MovePrice
import KernelSum
import SpinFree

/-!
# Transfer of the one-step estimate to all lifted offsets
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}
variable {S : Directions (Section β)} {R : Section α →ₗ[ℂ] Section β}

def spinLinear (R : Section α →ₗ[ℂ] Section β) : Prop :=
  ∀ (f : Spin →L[ℂ] Spin) (u : Section α), R (spinOp f u) = spinOp f (R u)

theorem transfer_word (a : stepPrice R T S b) (hb : 0 ≤ b) (e : spinLinear R)
    (k : ℕ) (v : Section α) :
    ‖R (fullWord T k v) - fullWord S k (R v)‖ ≤ b*‖v‖*secondMoment := by
  let r (z : Index) := R (ride T (readPath z) v) - ride S (readPath z) (R v)
  have h (z : Index) : ‖r z‖ ≤ b*‖v‖*(1+indexLength z)^2 := by
    have c := walk_move a (readPath z) v
    rw [read_length,mul_comm] at c
    have hn := index_nonneg z
    exact c.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  obtain ⟨s,q⟩ := spin_weight k r (by positivity) h
  have sum := (R.toContinuousLinearMap.hasSum (word_series T k v)).sub (word_series S k (R v))
  have t : HasSum (fun z => spinOp (KOp k z) (r z))
      (R (fullWord T k v) - fullWord S k (R v)) := by
    change HasSum (fun z => R (spinPath T k v z) - spinPath S k (R v) z) _ at sum
    simp only [spinPath,e _ _,←map_sub] at sum
    exact sum
  rw [←t.tsum_eq]
  exact q

theorem transfer_exact (a : stepPrice R T S 0) (e : spinLinear R)
    (k : ℕ) (v : Section α) :
    R (fullWord T k v) = fullWord S k (R v) := by
  have t := transfer_word a le_rfl e k v
  rw [zero_mul,zero_mul] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp t)

def plaquetteCost (T : Directions (Section α)) (b : ℝ) : Prop :=
  ∀ i j v, ‖T i (T j v) - T j (T i v)‖ ≤ b*‖v‖

theorem commute_word (e : spinFree T) (a : plaquetteCost T b) (hb : 0 ≤ b)
    (k : ℕ) (i : Fin 4) :
    commutePrice (fullWord T k) (T i) (b*secondMoment) := by
  let U := (T i).toLinearEquiv.toLinearMap
  have p : stepPrice U T T b := fun j v => a i j v
  have r : spinLinear U := fun f v => e i f v
  intro u
  exact (transfer_word p hb r k u).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.transfer_word
#print axioms XuGap.MagneticGrid.transfer_exact
#print axioms XuGap.MagneticGrid.commute_word
