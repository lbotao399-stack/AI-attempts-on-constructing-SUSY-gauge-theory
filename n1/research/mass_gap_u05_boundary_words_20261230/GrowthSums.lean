import BoundaryWords.Growth

/-! Finite sums and arbitrary fixed real powers of the spacing preserve polynomial growth. The physical period stays fixed. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology LatticeGap
variable {tr : Trajectory} {f g : ℕ → ℝ} {i N k l : ℕ}

theorem Grows.add (a : Grows tr f) (b : Grows tr g) : Grows tr (fun N => f N + g N) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,s⟩ := b
  refine ⟨max k l + 1,?_⟩
  filter_upwards [h,s,scale_ge tr 2] with N hN sN p
  have q : 1 ≤ scale tr N := by linarith
  have x := hN.trans (pow_le_pow_right₀ q (le_max_left k l))
  have y := sN.trans (pow_le_pow_right₀ q (le_max_right k l))
  apply (abs_add_le _ _).trans ((add_le_add x y).trans ?_)
  rw [pow_succ,← two_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left p (pow_nonneg (scale_pos tr _).le _)

theorem growth_sum {I : Type} (s : Finset I) (f : I → ℕ → ℝ)
    (h : ∀ i ∈ s, Grows tr (f i)) : Grows tr (fun N => ∑ i ∈ s, f i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_const tr 0
  | @insert i s a ih =>
    simp only [Finset.sum_insert a]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j g => h j (Finset.mem_insert_of_mem g))

theorem spacing_power (tr : Trajectory) (s : ℝ) : Grows tr (fun N => tr.a N ^ s) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (-s)
  refine ⟨k,?_⟩
  filter_upwards [tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N n
  rw [abs_of_nonneg (Real.rpow_nonneg (tr.a_pos _).le _),scale,inv_pow,
    ← Real.rpow_natCast,← Real.rpow_neg (tr.a_pos _).le]
  exact Real.rpow_le_rpow_of_exponent_ge (tr.a_pos _) (le_of_lt n) (by linarith)

theorem growth_scale (tr : Trajectory) : Grows tr (scale tr) :=
  ⟨1,Eventually.of_forall fun N => by rw [abs_of_pos (scale_pos tr _),pow_one]⟩

theorem growth_sites (tr : Trajectory) (i : ℕ) : Grows tr (fun N => (tr.size i N:ℝ)) := by
  apply ((growth_const tr (tr.side i)).mul (growth_scale tr)).mono
  refine Eventually.of_forall fun N => ⟨by positivity,?_⟩
  rw [scale,← div_eq_mul_inv,le_div_iff₀ (tr.a_pos N)]
  exact (tr.lattice_side i N).le

#print axioms BoundaryWords.Grows.add
#print axioms BoundaryWords.growth_sum
#print axioms BoundaryWords.spacing_power
#print axioms BoundaryWords.growth_scale
#print axioms BoundaryWords.growth_sites

end BoundaryWords
end
