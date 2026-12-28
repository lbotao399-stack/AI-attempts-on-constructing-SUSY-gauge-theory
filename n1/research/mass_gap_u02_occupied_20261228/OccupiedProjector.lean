import XuGap.PartnerOrientation
import XuGap.CoordinateLine
import XuGap.EvenModes

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The two occupied projections in the actual regulator

They are orthogonal projections commuting with the quaternionic
real structure. Positivity of the Wilson spectral gap is used
only for the interacting projector.
-/

variable {n : ℕ}

def Jslot (n : ℕ) : Op n := liftSpin spinJ

theorem Jslot_t : (Jslot n)ᵀ = -Jslot n := by
  have h := skewJ_transpose (n := n)
  rwa [Matrix.transpose_neg,neg_eq_iff_eq_neg] at h

theorem Jslot_sq : Jslot n * Jslot n = -1 := by
  have h := J_inverse (n := n)
  rwa [mul_neg,neg_eq_iff_eq_neg] at h

theorem Jslot_real : (Jslot n).map conj = Jslot n := by
  ext i j
  rw [Jslot,Matrix.map_apply,slot_entry]
  split
  · exact (slotSwap n).real _
  · exact map_zero _

structure Quaternionic (P : Op n) : Prop where
  sq : P * P = P
  adjoint : star P = P
  fixed : (slotSwap n).fixed P

theorem Quaternionic.transposed {P : Op n} (h : Quaternionic P) : Pᵀ * Jslot n = Jslot n * P := by
  have t := transpose_J P h.adjoint h.fixed
  rwa [mul_neg,neg_mul,neg_inj] at t

def upper (T : Op n) : Op n := (1/2:ℂ) • (1+T)

theorem upper_projector (T : Op n) (s : T*T = 1) (a : star T = T)
    (q : (slotSwap n).fixed T) : Quaternionic (upper T) where
  sq := by
    simp only [upper,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,add_mul,mul_add,
      one_mul,mul_one,s]
    module
  adjoint := by simp [upper,star_smul,a]
  fixed := (slotSwap n).fixed_smul (by simp [map_ofNat]) ((slotSwap n).fixed_sum (slotSwap n).fixed_one q)

def posChir (n : ℕ) : Op n := upper chir
def negChir (n : ℕ) : Op n := 1 - posChir n

theorem pos_quat : Quaternionic (posChir n) :=
  upper_projector _ chir_sq chir_star (fixed_lift gradingSpin real_grading)

theorem neg_quat : Quaternionic (negChir n) where
  sq := by rw [negChir,sub_mul,one_mul,mul_sub,mul_one,pos_quat.sq,sub_self,sub_zero]
  adjoint := by rw [negChir,star_sub,star_one,pos_quat.adjoint]
  fixed := (slotSwap n).fixed_sub (slotSwap n).fixed_one pos_quat.fixed

variable [NeZero n]

def wilsonSpace (U : Config n) : Op n := upper (polarity (wilsonH U))

theorem wilson_quat {U : Config n} {β : ℝ} (ha : gaugeDensity β U ≠ 0) :
    Quaternionic (wilsonSpace U) :=
  upper_projector _ (polarity_sq β U ha) (polarity_star β U ha) (fixed_polarity β U ha)

#print axioms XuGap.OriginalMeasure.Occupied.Jslot_t
#print axioms XuGap.OriginalMeasure.Occupied.Jslot_sq
#print axioms XuGap.OriginalMeasure.Occupied.Jslot_real
#print axioms XuGap.OriginalMeasure.Occupied.Quaternionic.transposed
#print axioms XuGap.OriginalMeasure.Occupied.upper_projector
#print axioms XuGap.OriginalMeasure.Occupied.pos_quat
#print axioms XuGap.OriginalMeasure.Occupied.neg_quat
#print axioms XuGap.OriginalMeasure.Occupied.wilson_quat

end XuGap.OriginalMeasure.Occupied
