import PhysicalWindows.Parents

/-! The omitted rows have zero projected linear part. Their constants stay in the scalar energy and do not affect the projected force. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 ActualFiniteSU2OverlapU01
variable {n : ℕ} {I F : Type} [Fintype F]
    {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {read : F → Finset (Link n)} {live fixed : Finset (Link n)}
    {offset : Coordinate n → ℝ}

theorem inactive_row (mask : W.active = activeSet live) (support : possible V read)
    {j : F} (omitted : j ∉ parents live read) (z : Coordinate n) : W.coeff V j z = 0 := by
  rw [Windows.coeff,mask]
  split
  · next h => exact support _ _ fun g => omitted (selected.mpr ⟨z.1,g,(Finset.mem_product.mp h).1⟩)
  rfl

theorem omit_sum (mask : W.active = activeSet live) (support : possible V read)
    (z : Coordinate n) (g : F → ℝ) :
    (∑ j, W.coeff (keep live read V) j z * g j.val) = ∑ j, W.coeff V j z * g j := by
  change (∑ j : parents live read, W.coeff V j.val z * g j.val) = _
  rw [Finset.sum_coe_sort (parents live read) (fun j => W.coeff V j z * g j)]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ bad => by
    rw [inactive_row mask support bad,zero_mul]

theorem omit_gram (mask : W.active = activeSet live) (support : possible V read) :
    fullSelectedGram W (keep live read V) = fullSelectedGram W V := by
  funext x y
  unfold fullSelectedGram
  exact congrArg (· + _) (omit_sum mask support x (fun j => W.coeff V j y))

theorem omit_source (mask : W.active = activeSet live) (support : possible V read) :
    fullSelectedSource W (keep live read V) = fullSelectedSource W V := by
  funext x
  exact omit_sum mask support x V.f

theorem omit_frozen (mask : W.active = activeSet live) (support : possible V read) :
    fullSelectedSource W (keep live read (held fixed offset V)) =
      fullSelectedSource W (held fixed offset V) :=
  omit_source mask (V := held fixed offset V) (read := read) support

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.inactive_row
#print axioms XuGap.PhysicalWindows.omit_sum
#print axioms XuGap.PhysicalWindows.omit_gram
#print axioms XuGap.PhysicalWindows.omit_source
#print axioms XuGap.PhysicalWindows.omit_frozen
