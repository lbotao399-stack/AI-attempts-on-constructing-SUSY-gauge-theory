import ChargeLimit.HeatChain
import ChargeLimit.HeatEnvelope

/-! The endpoints remove exactly the two outer heat factors, so the
ordered product defines a single analytic scalar on the entire tube. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

structure Ends (K : Flow E) where
  read : EndOp E →L[ℂ] ℂ
  one : read 1 = 1
  contract : ‖read‖ ≤ 1
  invariant : ∀ s, 0 < s → ∀ M, read (K.act (tick s) * M * K.act (tick s)) = read M

namespace Rows
variable (A : Rows K) (V : Ends K) (l : Fin (n+1) → Paper.Field)

open Classical in
def nonempty (l : Fin (n+1) → Paper.Field) (z : ComplexPoints (n+1)) :=
  if h : ∃ e, Fits e z then V.read (A.chain h.choose l z) else 0

def kernel : {k : ℕ} → (Fin k → Paper.Field) → ComplexPoints k → ℂ
  | 0, _, _ => 1
  | _+1, l, z => A.nonempty V l z

variable [CompleteSpace E]

lemma change_split (he : Fits e z) (hs : Fits s z) (hlt : e < s) :
    V.read (A.chain s l z) = V.read (A.chain e l z) := by
  have hh := A.chain_heat l he.1.1 (sub_pos.mpr hlt)
    (show Fits (e+(s-e)) z by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hh
  rw [hh,V.invariant _ (sub_pos.mpr hlt)]

theorem evaluate (h : Fits e z) : A.kernel V l z = V.read (A.chain e l z) := by
  have hu : ∃ e, Fits e z := ⟨e,h⟩
  rw [kernel,nonempty,dif_pos hu]
  rcases lt_trichotomy e hu.choose with ht|ht|ht
  · exact A.change_split V l h hu.choose_spec ht
  · rw [ht]
  exact (A.change_split V l hu.choose_spec h ht).symm

lemma kernel_diff (h : Fits e z) : DifferentiableAt ℂ (A.kernel V l) z := by
  have he : A.kernel V l =ᶠ[𝓝 z] (V.read ∘ A.chain e l) :=
    ((Fits.open_set n e).eventually_mem h).mono (fun w hw => A.evaluate V l hw)
  exact (V.read.differentiableAt.comp z (A.chain_diff l h)).congr_of_eventuallyEq he

theorem kernel_bound {k : ℕ} (a : Fin k → Paper.Field) :
    ∃ N C, Bound (A.kernel V a) N C := by
  cases k with
  | zero =>
    refine ⟨0,1,zero_le_one,differentiableOn_const _,fun d _ _ w _ => ?_⟩
    simp [kernel]
  | succ n =>
    obtain ⟨q,B,hB,h⟩ := A.chain_bound a
    refine ⟨q,B*2^q,by positivity,?_,fun d hd h1 w hw => ?_⟩
    · intro w hw
      obtain ⟨e,he⟩ := fits_exists hw
      exact (A.kernel_diff V a he).differentiableWithinAt
    have hh := fits_margin ⟨hd,h1⟩ hw
    rw [A.evaluate V a hh]
    refine (V.read.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) V.contract).trans
      ((h _ _ hh).trans_eq ?_))
    rw [inv_div,div_eq_mul_inv,mul_pow,mul_assoc]

end Rows
end ChargeLimit.Heat
