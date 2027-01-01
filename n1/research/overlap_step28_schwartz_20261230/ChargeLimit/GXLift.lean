import ChargeLimit.GXRealize

/-! Lift the scalar completion to four identical polarization copies on the same momentum mesh. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}
variable {P : Jet I J} {Q : Jet J K}
  {f : ℝ → ℝ → Mat (M × I) (M × J)} {g : ℝ → ℝ → Mat (M × J) (M × K)}
variable {R S : Jet Sc Sc}

def copies (X : Mat (M × Sc) (M × Sc)) : Mat (M × Pol) (M × Pol) :=
  of fun a b => if a.2 = b.2 then X (a.1,()) (b.1,()) else 0

omit [Fintype M] in
lemma copies_slot (σ : Equiv.Perm M) (X : M → Mat Sc Sc) :
    copies (slot σ X) = slot σ (fun k => X k () () • (1 : Mat Pol Pol)) := by
  ext a b
  by_cases e : a.2 = b.2 <;> simp [copies,slot,Matrix.one_apply,e]

lemma Data2.copies_of {f : ℝ → ℝ → Mat (M × Sc) (M × Sc)}
    {D A B C : Mat (M × Sc) (M × Sc)} (hf : Data2 f D A B C) :
    Data2 (fun x y => copies (f x y)) (copies D) (copies A) (copies B) (copies C) := by
  apply assemble
  intro a b
  simp only [copies,Matrix.of_apply]
  by_cases e : a.2 = b.2
  · simp only [if_pos e]
    exact hf.entry _ _
  simp only [if_neg e]
  exact Data2.const _

lemma Realizes.lift {f : ℝ → ℝ → Mat (M × Sc) (M × Sc)} (hf : Realizes f R p σ h w) :
    Realizes (fun x y => copies (f x y)) R.lift p σ h w := by
  unfold Realizes at hf
  have hh := Data2.copies_of (M:=M) (f:=f) hf
  simp only [flat,pair,move,copies_slot] at hh
  exact hh

end ChargeLimit.VectorLoop.FiniteDet
