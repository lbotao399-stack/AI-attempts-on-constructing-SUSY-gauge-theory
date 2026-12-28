import XuGap.WardTests
import XuGap.EdgeTangent
import XuGap.PairPerturbation
import XuGap.OriginalAssembly

/-!
# Finite Euler and supercurrent formulas on each literal U01 input

No derivative, inverse, vacuum witness, choice of sector, source
saturation assumption or regulator estimate is a theorem parameter.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01

variable (r : ActualU1FiniteRegulator)

theorem linkAction_massless_form (l : Link r.geometry.n) (a : Fin 3)
    (V : r.gaugeConfig) (hv : signBall V) :
    linkAction l a (actualU1Form r) V = charge * linkAction l a r.actualD V := by
  have hp : signBall (oneLinkPath l a (0,V)) := by rwa [oneLink_zero]
  have hd : PathC1 (fun p => r.actualD (oneLinkPath l a p)) (0,V) := by
    simp only [FixedRegulator.actualD,massive_zero]
    exact (oneLink_regular l a).dirac hp
  have he := pathSpeed_mul (pathC1_const (charge (n := r.geometry.n))) hd
  rw [pathSpeed_const,zero_mul,zero_add] at he
  exact he

theorem odd_fieldWord_zero (V : r.gaugeConfig) {k : ℕ} (h : k % 2 = 1)
    (R : Matrix (Fin k) r.slots ℂ) : fieldWord V masslessTuning k R = 0 := by
  have he := originalSlots_halves r.geometry.n
  rw [fieldWord_slot]
  exact slotWord_missing _ (slotCount_pos _) _ _ (by omega)

theorem scalar_word_odd_insertions (V : r.gaugeConfig) (v : r.slots → ℂ)
    (i j : r.slots) :
    originalProduct r V ![v] = 0 ∧
    originalProduct r V (appendedRows ![v] (Pi.single i 1) (Pi.single j 1)) = 0 := by
  simp only [originalProduct,odd_fieldWord_zero r V (k := 1) (by decide),
    odd_fieldWord_zero r V (k := 1+2) (by decide),mul_zero,and_self]

structure FiniteEulerLaw : Prop where
  measure : OriginalU02Law r
  gauge : ∀ (l : Link r.geometry.n) (a : Fin 3) (k : ℕ)
    (f : WardScalar r.geometry.n) (B : Fin k → WardRow r),
    originalLinkEuler r l a (fun V => f.value V) (wardRowsAt B)
  current : ∀ (k : ℕ) (f : WardScalar r.geometry.n) (u : WardRow r) (B : Fin k → WardRow r)
    (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ),
    currentWardStatement r ξ g (fun V => f.value V) (fun V => u.value V) (wardRowsAt B)
  scalar : ∀ (V : r.gaugeConfig) (k : ℕ) (_ : k%2 = 1) (R : Matrix (Fin k) r.slots ℂ),
    fieldWord V masslessTuning k R = 0
  kinetic : ∀ (l : Link r.geometry.n) (a : Fin 3) (V : r.gaugeConfig), originalActive r V →
    linkAction l a (actualU1Form r) V = charge * linkAction l a r.actualD V

theorem actualU1_euler_and_Ward : FiniteEulerLaw r where
  measure := actualU1_original_finite_law r
  gauge := fun l a _ f B => originalLinkEuler_of_rows (f.regular l a)
    (fun i => (B i).regular l a)
  current := fun _ f u B => original_physical_Ward f u B
  scalar := fun V _ h => odd_fieldWord_zero r V h
  kinetic := fun l a V h => linkAction_massless_form r l a V (active_signBall r.beta V h)

theorem actualU1_stage_euler_and_Ward (s : ActualU1FiniteStages) (j : ℕ) : FiniteEulerLaw (s j) :=
  actualU1_euler_and_Ward _

end XuGap

#print axioms XuGap.linkAction_massless_form
#print axioms XuGap.odd_fieldWord_zero
#print axioms XuGap.scalar_word_odd_insertions
#print axioms XuGap.actualU1_euler_and_Ward
#print axioms XuGap.actualU1_stage_euler_and_Ward
