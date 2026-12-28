import PairChange

/-!
# The literal ordered pair of marked sums on the terminal occupied state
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
variable {u v w t : Fields n} {f g : Site n → ℝ}

def markedPair (Z : Reading d m) (f g : Site n → ℝ) (u v w t : Fields n) :=
  ∑ i : RootColor n, ∑ j : RootColor n, (f i.1:ℂ)*(g j.1:ℂ) *
    markedEntry Z [u,v,w,t] (fourLetters (fieldUnit i 0) (fieldUnit i 1) (fieldUnit j 0) (fieldUnit j 1))

omit [NeZero n] in
theorem pair_sum (f g : Site n → ℝ) (u v w t : Fields n) :
    (∑ i : RootColor n, ∑ j : RootColor n, (f i.1:ℂ)*(g j.1:ℂ) *
      fourMinors u v w t (fieldUnit i 0) (fieldUnit i 1) (fieldUnit j 0) (fieldUnit j 1)) =
      creationPair f g u v w t := by
  simp only [creationPair,pairForm,sum_mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold siteMinor fourMinors
  ring

theorem pair_factor (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (f g : Site n → ℝ) :
    markedPair Z f g u v w t = Z.D.det *
      creationPair f g (particle d u) (particle d v) (particle d w) (particle d t) := by
  rw [markedPair,←pair_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [marked_four o T p a b c,mul_left_comm]

theorem pair_with_error (o : Ordered Z) (T : BandSlope d)
    (p : unitTest f) (q : unitTest g)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖w‖ = 1) (e : ‖t‖ = 1) :
    ∃ δ : ℂ, ‖δ‖ ≤ 24*B*(n:ℝ)⁻¹^2 ∧
      markedPair Z f g u v w t = Z.D.det*(creationPair f g u v w t + δ) := by
  refine ⟨_,creation_change p q hu hv hw ht a b c e,?_⟩
  rw [add_sub_cancel,pair_factor o T hu hv hw ht]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pair_sum
#print axioms XuGap.MagneticGrid.pair_factor
#print axioms XuGap.MagneticGrid.pair_with_error
