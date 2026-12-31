import WickJets.Evaluate

/-! Every endpoint uses the original price after summing the complete series. The field may vary at every step of every path. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}
variable (T : Walks A K u D) (a : E) {ε : ℝ} (hd : 0 ≤ D)
    (hε : 0 < ε) (gap : (K:ℝ)*ε ≤ α)

include hd hε gap in
theorem Walks.path_bound (i : I) (j : J) (p : (A.get i j).Path) (z : Ω) :
    priced K a (D*(1+ε⁻¹)) ((A.get i j).weight p) ((T i j).value z p) := by
  have h := ((T i j).mark hd).bound z p a
  refine ⟨h.1,fun k hk => (h.2 k hk).trans ?_⟩
  have g : ((1*K:ℕ):ℝ)*ε ≤ α-0 := by simpa using gap
  have f := mul_le_mul_of_nonneg_right (absorb hε g ((A.get i j).len p) hd hk) ((A.get i j).nn p)
  rw [sub_zero,pow_one,pow_one,mul_assoc _ _ ((A.get i j).bound p)] at f
  rw [pow_one]
  exact f

include hd hε gap in
theorem Walks.endpoint (i : I) (j : J) (z : Ω) :
    priced K a (D*(1+ε⁻¹)) (A.price i j) (fun b => (T.evaluate b).read z i j) :=
  sum_rates (A.get i j).weight (A.get i j).finite (fun p => (T i j).value z p)
    (fun p b => T.path_bound b hd hε gap i j p z) a

include hd hε gap in
theorem Walks.two_ends [Fintype I] [Fintype J] {s : ℝ} (h : A.both s) (z : Ω)
    (k : ℕ) (hk : k ≤ K) :
    let cost := fun i j => ‖iteratedFDeriv ℝ k (fun b => (T.evaluate b).read z i j) a‖
    (∀ i, ∑ j, cost i j ≤ (D*(1+ε⁻¹))^k*s) ∧
    (∀ j, ∑ i, cost i j ≤ (D*(1+ε⁻¹))^k*s) := by
  intro cost
  have point (i : I) (j : J) := (T.endpoint a hd hε gap i j z).2 k hk
  constructor
  · intro i
    refine le_trans (Finset.sum_le_sum fun j _ => point i j) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 i) (by positivity)
  intro j
  refine le_trans (Finset.sum_le_sum fun i _ => point i j) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.2 j) (by positivity)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walks.path_bound
#print axioms XuGap.WickJets.Walks.endpoint
#print axioms XuGap.WickJets.Walks.two_ends
