import WordVolume

/-!
# All four-letter charge sectors in the leading term
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

variable {f : State n} {u v w t : Fields n}

def topSlot (z : Source n) : Fields n := if z.1 then z.2 else 0

theorem mixed_exchange (u : Fields n) (x : Source n) (f : State n) :
    eraseField u (finalLetter T x f) =
      ⟪u,birth d T (topSlot x)⟫_ℂ • f - finalLetter T x (eraseField u f) := by
  rw [exchange_letter]
  rcases x with ⟨_|_,v⟩
  · simp [contractLetter,topSlot,birth,particle]
  · rfl

theorem erase_mixed_one (p : eraseField u f = 0) (x : Source n) :
    eraseField u (finalLetter T x f) = ⟪u,birth d T (topSlot x)⟫_ℂ • f := by rw [mixed_exchange,p,map_zero,sub_zero]

theorem erase_mixed_two (p : eraseField u f = 0) (x y : Source n) :
    eraseField u (finalLetter T x (finalLetter T y f)) =
      ⟪u,birth d T (topSlot x)⟫_ℂ • finalLetter T y f - ⟪u,birth d T (topSlot y)⟫_ℂ • finalLetter T x f := by
  rw [mixed_exchange,erase_mixed_one p,map_smul]

theorem strip_mixed_two (p : eraseField u f = 0) (q : eraseField v f = 0) (x y : Source n) :
    strip [u,v] (finalLetter T x (finalLetter T y f)) = minorPair u v (birth d T (topSlot x)) (birth d T (topSlot y)) • f := by
  change eraseField v (eraseField u _) = _
  rw [erase_mixed_two p,map_sub,map_smul,map_smul,erase_mixed_one q,erase_mixed_one q,
    smul_smul,smul_smul,minorPair,sub_smul]

theorem erase_mixed_three (p : eraseField u f = 0) (x y z : Source n) :
    eraseField u (finalLetter T x (finalLetter T y (finalLetter T z f))) =
      ⟪u,birth d T (topSlot x)⟫_ℂ • finalLetter T y (finalLetter T z f) -
      (⟪u,birth d T (topSlot y)⟫_ℂ • finalLetter T x (finalLetter T z f) - ⟪u,birth d T (topSlot z)⟫_ℂ • finalLetter T x (finalLetter T y f)) := by
  rw [mixed_exchange,erase_mixed_two p,map_sub,map_smul,map_smul]

theorem strip_mixed_three (p : eraseField u f = 0) (q : eraseField v f = 0)
    (r : eraseField w f = 0) (x y z : Source n) :
    strip [u,v,w] (finalLetter T x (finalLetter T y (finalLetter T z f))) = minorTriple u v w (birth d T (topSlot x)) (birth d T (topSlot y)) (birth d T (topSlot z)) • f := by
  rw [strip_cons,erase_mixed_three p]
  simp only [map_sub,map_smul,strip_mixed_two q r,smul_smul,minorTriple,add_smul,sub_smul]
  abel

theorem strip_mixed_four (p : eraseField u f = 0) (q : eraseField v f = 0)
    (a : eraseField w f = 0) (b : eraseField t f = 0) (x y z r : Source n) :
    strip [u,v,w,t] (finalLetter T x (finalLetter T y (finalLetter T z (finalLetter T r f)))) =
      fourMinors u v w t (birth d T (topSlot x)) (birth d T (topSlot y)) (birth d T (topSlot z)) (birth d T (topSlot r)) • f := by
  rw [strip_cons,mixed_exchange,erase_mixed_three p,←laplace_four]
  simp only [map_sub,map_smul,strip_mixed_three q a b,smul_smul,sub_smul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mixed_exchange
#print axioms XuGap.MagneticGrid.erase_mixed_one
#print axioms XuGap.MagneticGrid.erase_mixed_two
#print axioms XuGap.MagneticGrid.strip_mixed_two
#print axioms XuGap.MagneticGrid.erase_mixed_three
#print axioms XuGap.MagneticGrid.strip_mixed_three
#print axioms XuGap.MagneticGrid.strip_mixed_four
