import XuGap.NativePairMarginalIntegral947
namespace XuGap.NativePairActualSelectedScalarLimit947
noncomputable section
open Filter Topology
open scoped BigOperators
variable {I D:Type*} [Fintype I]

/-- Exact final scalar lower-bound conversion for the fixed original
profile roster. Source ratios use the SAME compensated partition and
raw numerator at every retained depth. The original P Ward/Functional
identity identifies the common scalar ξP and the same A scalar ξA;
profile factors are their literal nonnegative integrals and the
physical d⁸ from the two source scales. No independent nonvanishing
or adaptive profile choice. -/
theorem actual_selected_scalar_lower (l:Filter D) [NeBot l]
    (Z u:D→ℝ) (N:I→D→ℝ) (C b d:ℝ) (hC:0<C) (hb:0<b) (hd:0<d)
    (hbound:∀ᶠ j in l,0<Real.exp (-(u j))*Z j ∧
      Real.exp (-(u j))*Z j≤C ∧ b≤∑ i,Real.exp (-(u j))*N i j)
    (fMass gMass:I→ℝ) (hf:∀ i,0≤fMass i) (hg:∀ i,0≤gMass i)
    (ξP ξA:ℝ) (hSame:ξP=ξA)
    (hlim:∀ i,Tendsto (fun j=>N i j/Z j) l
      (𝓝 (ξP*(d^8*fMass i*gMass i)))):
    (0<∑ i,d^8*fMass i*gMass i) ∧
    (b/(C*(∑ i,d^8*fMass i*gMass i))≤ξA) ∧ 0<ξA:=by
  have hp: b/C≤ξP*(∑ i,d^8*fMass i*gMass i):=by
    have h:=(XuGap.NativePairMarginalIntegral947.fixed_roster_positive_limit
      l Z u N C b hC hb hbound (fun i=>ξP*(d^8*fMass i*gMass i)) hlim).1
    simpa only [Finset.mul_sum] using h
  let W:ℝ:=∑ i,d^8*fMass i*gMass i
  have hW0:0≤W:=Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (pow_nonneg hd.le _) (hf i)) (hg i)
  have hWp:0<W:=by
    by_contra! h
    have hz:W=0:=le_antisymm h hW0
    change b/C≤ξP*W at hp
    rw [hz,mul_zero] at hp
    exact (not_le_of_gt (div_pos hb hC)) hp
  have hLower:b/(C*W)≤ξA:=by
    apply (div_le_iff₀ (mul_pos hC hWp)).2
    rw [←hSame]
    calc
      b≤(ξP*W)*C:=(div_le_iff₀ hC).1 hp
      _=ξP*(C*W):=by ring
  exact ⟨hWp,hLower,(div_pos hb (mul_pos hC hWp)).trans_le hLower⟩
end
end XuGap.NativePairActualSelectedScalarLimit947
#print axioms XuGap.NativePairActualSelectedScalarLimit947.actual_selected_scalar_lower
