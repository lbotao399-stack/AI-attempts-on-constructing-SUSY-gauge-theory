import ExactContacts.TreeFrame
import ExactContacts.LocalScale

/-!
# A witness in every gauge frame of a shrinking local box
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open TwistedVacuum (gauge)
variable {F : Config n → ℂ} {m : ℕ} {H r : ℝ}

def Visible (R r : ℝ) (F : Config n → ℂ) : Prop :=
  ∀ f : Site n → SU2, ∃ V : Config n, (∀ l, ‖(1:Mat2) - fundamental (V l)‖ ≤ 2/R) ∧
    r ≤ ‖F (gauge ∅ f V)‖

def enlarged (x : Site n) (m : ℕ) := region x m ∪ region (origin x m) (8*m+1)

theorem enlarged_card (x : Site n) (m : ℕ) :
    (enlarged x m).card ≤ capacity m + capacity (8*m+1) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (region_card _ _) (region_card _ _))

theorem visible_nearby (x : Site n) (g : 0 ≤ β) (v : 1 ≤ H) (k : 2*m+1 < n)
    (w : Visible (Real.sqrt (β+1)) r F) (s : Supported (region x m) F) :
    Nearby (enlarged x m) (Real.sqrt (β+1)) (2+(8*m:ℕ)*(2*H)) H r F
      (penalty β (origin x m) (8*m)) := by
  intro U y
  let f := frame U (origin x m)
  obtain ⟨V,u,t⟩ := w f
  have a := frame_close y g (Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1))
    (Real.sq_sqrt (by positivity)) v k u
  let A := fun l => if l ∈ region x m then gauge ∅ f V l else U l
  have b (l) (h : l ∈ region x m) : A l = gauge ∅ f V l := if_pos h
  refine ⟨A,?_,by rwa [s A _ b]⟩
  intro l _
  by_cases e : l ∈ region x m
  · rw [b l e]
    exact a l e
  rw [show A l = U l from if_neg e,sub_self,norm_zero]
  positivity

end ExactContacts.Fluctuation
