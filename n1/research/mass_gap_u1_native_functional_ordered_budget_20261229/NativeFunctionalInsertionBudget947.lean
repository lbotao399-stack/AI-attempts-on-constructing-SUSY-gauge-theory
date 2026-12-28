import XuGap.ActualAuxiliaryComparison
namespace XuGap.NativeFunctionalInsertionBudget947
noncomputable section
open XuGap.ActualAuxiliaryComparison

/-- Functional (6): put the actual distinguished small factor
inside the complete A bound. The original comparison propagates
the whole difference (including new scalar emissions). At δ=0
this remains valid without dividing by δ or by a canceling K. -/
theorem marked_small_terminal (N:ℕ) (c δ:ℝ) (u B W D:ℕ→ℝ)
    (hδ:0≤δ) (hc:0<c) (hu:∀s,0≤u s) (hv:∀s,3*u s≤u (s+1))
    (hB:∀s,0≤B s) (hW:∀s,0≤W s) (hWstep:∀s,W (s+1)≤B s*W s)
    (hreserve:∀s,(B s)^2≤Real.exp (c*u s/4))
    (hsmall:∀s,Real.exp (-c*u s/4)≤1/2)
    (hD:∀s<N,D s≤B s*(D (s+1)+Real.exp (-c*u s)*(δ*W (s+1))))
    (hbirth:D N≤δ*W N*Real.exp (-c*u N/2)):
    ∀s≤N,D s≤δ*W s*Real.exp (-c*u s/2):=by
  apply lift_difference_history N c u B (fun s=>δ*W s) D hc hu hv hB
  · intro s
    exact mul_nonneg hδ (hW s)
  · intro s
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (hWstep s) hδ
  · exact hreserve
  · exact hsmall
  · exact hD
  · exact hbirth

end
end XuGap.NativeFunctionalInsertionBudget947
#print axioms XuGap.NativeFunctionalInsertionBudget947.marked_small_terminal

