import IrClaim
import IrCut
import IrReflect
import GoT.Proof.VectorMeasure
import GoT.Proof.SymbolBound
import GoT.Lib.Move

/-!
# A matrix coefficient with spectra in both time directions is constant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open BorelCalculus

theorem opposite : Opposite := by
  intro H _ _ _ U s a b c d e x
  have j := Proof.VectorMeasure Proof.SymbolBound H U s
  choose μ hμ k q using j
  have h (y : E4) : B μ (character y) a b = B (reflected μ) (character y) c d := by
    rw [evaluate_character,B_char q,B_char q,e]
  have z := Meas.ext (B_meas hμ a b) (B_meas (finite_reflected μ hμ) c d) h (bdd x)
  have m := ext_cone μ k (fun p hp => positive x hp) a b
  have n := ext_cone μ k (f := fun p => cut x (-p)) (g := character 0)
    (fun _ hp => negative x hp) c d
  change B μ (cut x) a b = B (reflected μ) (cut x) c d at z
  rw [m,integrate_map μ (bdd x),n,B_char q,B_char q,Move.trans_zero] at z
  have h0 := e 0
  rw [neg_zero,Move.trans_zero,Move.trans_zero] at h0
  exact z.trans h0.symm

#print axioms LocalCommutant.opposite
end LocalCommutant
