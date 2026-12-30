import XuGap.WardTaperEnergy
import Mathlib.Tactic.NoncommRing

/-!
# Column contractions and a sum of squares at the physical determinant power
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem compression_identity (P Q T Z V F : Matrix I I ℂ) (hf : F = P*T+Q*Z)
    (h : Tᴴ*T + Zᴴ*Z + (Vᴴ*V+Vᴴ*V) = 1) :
    P*Pᴴ+Q*Qᴴ-F*Fᴴ =
      (P-F*Tᴴ)*(P-F*Tᴴ)ᴴ+(Q-F*Zᴴ)*(Q-F*Zᴴ)ᴴ+
        ((F*Vᴴ)*(F*Vᴴ)ᴴ + (F*Vᴴ)*(F*Vᴴ)ᴴ) := by
  have he := congrArg (fun a => F*a*Fᴴ) h
  simp only [Matrix.mul_one] at he
  calc
    _ = P*Pᴴ+Q*Qᴴ-(P*T+Q*Z)*Fᴴ-F*(P*T+Q*Z)ᴴ + F*Fᴴ := by rw [← hf]; abel
    _ = _ := by
      rw [← he]
      simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      noncomm_ring

theorem compression (P Q T Z V : Matrix I I ℂ)
    (h : Tᴴ*T + Zᴴ*Z + (Vᴴ*V+Vᴴ*V) = 1) :
    energy (P*T+Q*Z) ≤ energy P + energy Q := by
  let F := P*T+Q*Z
  have he := congrArg (fun a : Matrix I I ℂ => a.trace.re)
    (compression_identity P Q T Z V F rfl h)
  simp only [Matrix.trace_sub,Matrix.trace_add,Complex.add_re,Complex.sub_re] at he
  change energy P + energy Q - energy F = energy (P-F*Tᴴ) + energy (Q-F*Zᴴ) +
    (energy (F*Vᴴ) + energy (F*Vᴴ)) at he
  rw [← sub_nonneg,he]
  exact add_nonneg (add_nonneg (energy_nn _) (energy_nn _)) (add_nonneg (energy_nn _) (energy_nn _))

#print axioms XuGap.WardTaper.compression_identity
#print axioms XuGap.WardTaper.compression

end XuGap.WardTaper
