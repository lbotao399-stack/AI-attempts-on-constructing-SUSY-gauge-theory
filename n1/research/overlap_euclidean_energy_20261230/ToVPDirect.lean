import ToVPClaim
import ToVPTime
import ToVPConverge

/-! A finite profile test implies the limit and integrability conditions of Entries. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory
namespace OSInsertion
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bound_from_diagonal {x : ℕ → H} {z : ℂ}
    (a : Tendsto (fun j => ⟪x j,x j⟫_ℂ) atTop (𝓝 z)) :
    ∃ C, ∀ j, ‖x j‖ ≤ C := by
  have l := ((Complex.continuous_re.tendsto _).comp a).sqrt
  obtain ⟨C,c⟩ := l.bddAbove_range
  refine ⟨C,fun j => ?_⟩
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x j)]
  exact c (Set.mem_range_self j)

theorem direct : DirectClaim := by
  intro T L P R h A b input
  obtain ⟨n,l,V,g,u,C,p,F,Z,o,f,r,t⟩ := input
  refine ⟨n,V,g,u,smearing r,?_⟩
  filter_upwards [distinct_time (n := n+1)] with x dx hx
  have pos (i : Fin (n+1)) : 0 < x i 0 := by
    have m : l i ∈ b.val := by rw [o]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (b.property.2 _ m).2 _ (f x hx i)
  obtain ⟨s,shrinks,read⟩ := t x hx dx
  refine ⟨⟨pos,dx⟩,⟨_,gram_limit r hx⟩,s,shrinks,?_⟩
  intro Q lift
  obtain ⟨⟨c,d⟩,j⟩ := read Q lift
  refine ⟨bound_from_diagonal d,fun a => ?_⟩
  simpa only [sub_self] using (j a).sub (entry_limit r a hx)

#print axioms OSInsertion.bound_from_diagonal
#print axioms OSInsertion.direct
end OSInsertion
