import PhysicalComparison.Supply

/-! Summing all four boundary occurrences over the sorted physical plaquettes counts each positive bond exactly six times, even when the period is one. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01
open PatchGap (Plaquette)
open FrameComparison (boundary)
variable {m : ℕ} [NeZero m]

theorem pair_sum (f : Fin 4 → ℝ) :
    ∑ t : Direction, (f t.val.1 + f t.val.2) = 3 * ∑ i, f i := by
  let d := fun (i j : Fin 4) (h : i < j) => (⟨(i,j),h⟩ : Direction)
  have e : (Finset.univ : Finset Direction) =
      {d 0 1 (by decide), d 0 2 (by decide), d 0 3 (by decide), d 1 2 (by decide),
        d 1 3 (by decide), d 2 3 (by decide)} := by decide
  rw [e,Fin.sum_univ_four]
  simp [d,Subtype.ext_iff]
  ring

theorem around (v : Link m → ℝ) (i j : Fin 4) :
    (∑ x : Site m, boundary v x i j) = 2 * ((∑ x, v (x,i)) + ∑ x, v (x,j)) := by
  have h (s t : Fin 4) : ∑ x : Site m, v (advance x s,t) = ∑ x, v (x,t) :=
    Equiv.sum_comp (advancePerm s) (fun x => v (x,t))
  simp only [boundary,Finset.sum_add_distrib,h]
  ring

def perimeter (v : Link m → ℝ) (q : Plaquette m) :=
  boundary v q.1 q.2.val.1 q.2.val.2

theorem counted (v : Link m → ℝ) :
    ∑ q, perimeter v q = 6 * ∑ e, v e := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [perimeter,around,← Finset.mul_sum]
  rw [pair_sum (fun i => ∑ x, v (x,i)),Fintype.sum_prod_type,Finset.sum_comm]
  ring

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.pair_sum
#print axioms XuGap.PhysicalComparison.around
#print axioms XuGap.PhysicalComparison.perimeter
#print axioms XuGap.PhysicalComparison.counted
