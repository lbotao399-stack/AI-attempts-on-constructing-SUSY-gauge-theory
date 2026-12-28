import XuGap.PairIncrement
import XuGap.AffineSlope

/-!
# Repeated paired marks with no separation hypotheses

The induction retains an arbitrary positive background Z so that
the next direction can be tested at any nonnegative strength.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {n k : ℕ} [NeZero n]

def pairedIntegral (D Z : Op n) (B : Matrix (Fin k) (Slot n) ℂ) : ℂ :=
  slotWord (jointOrder (slotOrder n)) (pairPencil charge D Z) (jointRows B B)

theorem pairedIntegral_shift {f : Slot n → ℂ} {s : ℂ} (h : signedChiral f s)
    (D Z : Op n) (B : Matrix (Fin k) (Slot n) ℂ) (t : ℝ) :
    pairedIntegral D (Z + t • pairGram (originalJ n) f) B =
    pairedIntegral D Z B + ((t:ℂ) * -s) *
      pairedIntegral D Z (appendedRows B f (partner (originalJ n) f)) := by
  have := slotCount_pos n
  rw [pairedIntegral,pairedIntegral,pairedIntegral,h.increment,
    jointRows_two,exterior_affine _ (by omega)]

inductive completeMarks (n : ℕ) [NeZero n] :
    {l : ℕ} → Matrix (Fin l) (Slot n) ℂ → ℂ → Prop
  | empty : completeMarks n (0 : Matrix (Fin 0) (Slot n) ℂ) 1
  | step {l : ℕ} {B : Matrix (Fin l) (Slot n) ℂ} {c s : ℂ} {f : Slot n → ℂ}
      (prev : completeMarks n B c) (hc : signedChiral f s) :
      completeMarks n (appendedRows B f (partner (originalJ n) f)) (c * -s)

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem completeMarks.nonnegative (hu : originalActive r U)
    {B : Matrix (Fin k) r.slots ℂ} {c : ℂ} (hb : completeMarks r.geometry.n B c)
    (Z : Op r.geometry.n) (hs : pairShape Z) (hz : realCone Z) :
    0 ≤ c * pairedIntegral (r.actualD U) Z B := by
  induction hb generalizing Z with
  | empty =>
    have he : jointRows (0 : Matrix (Fin 0) r.slots ℂ) 0 = 0 := by ext i; exact Fin.elim0 i
    rw [one_mul,pairedIntegral,he]
    exact actual_gaugedPair_nonneg hu hs hz
  | @step l B c s f _ hc ih =>
    apply nonnegative_slope (a := c * pairedIntegral (r.actualD U) Z B)
    intro t ht
    have hp := ih _ (hs.add (hc.shape.scale t))
      (hz.add ((pairGram_cone (originalJ r.geometry.n) f).scale ht))
    rw [pairedIntegral_shift hc] at hp
    convert hp using 1
    ring

end XuGap

#print axioms XuGap.pairedIntegral_shift
#print axioms XuGap.completeMarks.nonnegative
