import FreeEnergyChoicesLite

/-! Mixed-species massless ordered annihilation heat reserve. The
boson and fermion selected-coordinate sums factor, so the exact
single-species inequality applies twice with independent counts.
No artificial factor of total particle number. -/
namespace FreeMixedEnergyChoicesLite
open scoped BigOperators
open FreeEnergyChoicesLite
noncomputable section

def selectedSum{m n:ℕ}(ω:Fin n→ℝ)(β:ℝ):ℝ:=
  ∑ f∈chosen m n,(∏ i,ω(f i))*Real.exp(β*(∑ i,ω(f i)))

theorem selectedSum_nonneg{m n:ℕ}(ω:Fin n→ℝ)(hω:∀i,0≤ω i)(β:ℝ):
    0≤selectedSum(m:=m)ω β:=by
  apply Finset.sum_nonneg
  intro f hf
  exact mul_nonneg(Finset.prod_nonneg fun i _=>hω _)(Real.exp_pos _).le

theorem mixed_heat_bound{m n r s:ℕ}
    (ω:Fin n→ℝ)(η:Fin s→ℝ)(hω:∀i,0≤ω i)(hη:∀i,0≤η i)(β:ℝ)(hβ:0<β):
    Real.exp(-2*β*(total ω+total η))*
      selectedSum(m:=m)ω β*selectedSum(m:=r)η β ≤
      ((m.factorial:ℝ)*(r.factorial:ℝ))/β^(m+r):=by
  have a:=heat_energy_bound(m:=m)ω hω β hβ
  have b:=heat_energy_bound(m:=r)η hη β hβ
  have e:Real.exp(-2*β*(total ω+total η))*
      selectedSum(m:=m)ω β*selectedSum(m:=r)η β=
      (Real.exp(-2*β*total ω)*selectedSum(m:=m)ω β)*
        (Real.exp(-2*β*total η)*selectedSum(m:=r)η β):=by
    rw[show -2*β*(total ω+total η)=(-2*β*total ω)+(-2*β*total η) by ring,Real.exp_add]
    ring
  rw[e]
  have c:0≤Real.exp(-2*β*total η)*selectedSum(m:=r)η β:=
    mul_nonneg(Real.exp_pos _).le(selectedSum_nonneg η hη β)
  have d:0≤(m.factorial:ℝ)/β^m:=by positivity
  have h:=mul_le_mul a b c d
  simpa[selectedSum,pow_add,div_mul_div_comm] using h

#print axioms FreeMixedEnergyChoicesLite.mixed_heat_bound
end
end FreeMixedEnergyChoicesLite
