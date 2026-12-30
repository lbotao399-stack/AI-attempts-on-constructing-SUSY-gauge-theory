import ActualMarkedProducts

/-! Literal sampled TimeOrdered bilinear correlations, on the unchanged
physical fine law; no coincident hierarchy claim. Both bilinear labels
can mix in a single actual parity-block Z. -/
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators SchwartzMap
open Step17Source.Occupied.NativePair Step17Source.Bilinear
open Step17Source.Occupied.Orientation

section Expand
variable {A:Type*} [Ring A] [Algebra ℂ A]

/-- Finite distribution of two label choices at each ordered occurrence,
no commutativity of A is used. -/
theorem ordered_mark_expansion (k : ℕ) (F : Fin k → Bool → A) (w : Fin k → Bool → ℂ) :
    (List.ofFn fun j => ∑ v : Bool,w j v • F j v).prod =
      ∑ v : Fin k → Bool, (∏ j,w j (v j)) • (List.ofFn fun j => F j (v j)).prod := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun j => F j.succ) (fun j => w j.succ)]
    have he : (∑ v : Fin (k+1)→Bool, (∏ j,w j (v j)) • (List.ofFn fun j => F j (v j)).prod) =
        ∑ p : Bool × (Fin k→Bool), (∏ j,w j (Fin.cons (α:=fun _ : Fin (k+1) => Bool) p.1 p.2 j)) •
          (List.ofFn fun j => F j (Fin.cons (α:=fun _ : Fin (k+1) => Bool) p.1 p.2 j)).prod := by
      apply (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Bool)) _ _ ?_).symm
      intro x
      rfl
    rw [he,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_succ,List.prod_cons,smul_mul_smul_comm]
end Expand

variable (N : ℕ+)

def markRoster {k : ℕ} (x : Fin k→Paper.Lattice N) (v : Fin k→Bool) : List (Mark N) :=
  List.ofFn (fun j => (x j,v j))

theorem markRoster_separated {k : ℕ} (x : Fin k→Paper.Lattice N) (v : Fin k→Bool)
    (hx : Function.Injective x) : (markRoster N x v).Pairwise (fun m m' => m.1≠m'.1) := by
  rw [markRoster,List.pairwise_ofFn]
  intro i j h
  exact fun e => (ne_of_lt h) (hx e)

theorem target_bilinear_row (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z)
    (x : Paper.Lattice N) (U : Paper.GaugeField (N*2)) (u : Bool) :
    ∑ m, Z (.bilinear u) m • Paper.latticeField x U m =
      ∑ v : Bool, Z (.bilinear u) (.bilinear v) • Paper.latticeField x (Paper.trivialField (N*2)) (.bilinear v) := by
  classical
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map bilinearEmbedding))]
  · rw [Finset.sum_map]
    rfl
  · intro m _ hn
    cases m with
    | bilinear v => exact False.elim (hn (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩))
    | strength ρ σ α => rw [hZ u ρ σ α,zero_smul]

theorem target_separated_marked_product_nonmix {k : ℕ} (x : Fin k→Paper.Lattice N) (v : Fin k→Bool)
    (U : Paper.GaugeField (N*2)) :
    (List.ofFn fun j=>Paper.latticeField (x j) U (.bilinear (v j))).prod = literalMarkWord N (markRoster N x v) := by
  unfold literalMarkWord markRoster
  rw [List.map_ofFn]
  rfl

def zCoeff {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ) (u v : Fin k→Bool) : ℂ :=
  ∏ j,Z (.bilinear (u j)) (.bilinear (v j))

theorem target_marked_product_expand {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z)
    (u : Fin k→Bool) (x : Fin k→Paper.Lattice N) (U : Paper.GaugeField (N*2)) :
    (List.ofFn fun j=> ∑ m, Z (.bilinear (u j)) m • Paper.latticeField (x j) U m).prod =
      ∑ v : Fin k→Bool,zCoeff Z u v • literalMarkWord N (markRoster N x v) := by
  simp only [target_bilinear_row N Z hZ]
  rw [ordered_mark_expansion]
  apply Finset.sum_congr rfl
  intro v _
  rw [target_separated_marked_product_nonmix]
  rfl

theorem target_mark_expectation_expand (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z)
    (u : Fin k→Bool) (x : Fin k→Paper.Lattice N) :
    Paper.expectation β c (fun U => (List.ofFn fun j=> ∑ m, Z (.bilinear (u j)) m • Paper.latticeField (x j) U m).prod) =
      ∑ v : Fin k→Bool,zCoeff Z u v * Paper.expectation β c (fun _=>literalMarkWord N (markRoster N x v)) := by
  have hfun : (fun U : Paper.GaugeField (N*2) => (List.ofFn fun j=>
      ∑ m, Z (.bilinear (u j)) m • Paper.latticeField (x j) U m).prod) =
      fun _ => ∑ v : Fin k→Bool,zCoeff Z u v • literalMarkWord N (markRoster N x v) := by
    funext U
    exact target_marked_product_expand N Z hZ u x U
  rw [hfun]
  unfold Paper.expectation Paper.latticeIntegral
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [←mul_div_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun U=> by ring
  · intro v _
    have hi := target_constant_integrable N β hc (literalMarkWord N (markRoster N x v))
    refine (hi.const_mul (zCoeff Z u v)).congr (ae_of_all _ fun U=> ?_)
    change zCoeff Z u v * ((Paper.wilsonWeight β c U:ℂ) *
      Paper.berezin (Paper.gaussian (targetKernel N U) * literalMarkWord N (markRoster N x v))) = _
    change _ = (Paper.wilsonWeight β c U:ℂ) * (zCoeff Z u v *
      Paper.berezin (Paper.gaussian (targetKernel N U) * literalMarkWord N (markRoster N x v)))
    ring

/-- Every sampled configuration carrying a nonzero TimeOrdered test has
strictly distinct spin sites. This uses the author's actual descending
coordinate convention, not an assumption of disjoint stochastic fields. -/
theorem timeOrdered_nonzero_distinct {k : ℕ} (a : ℝ)
    (f : 𝓢(Fin k → Paper.Space,ℂ)) (hf : Paper.TimeOrdered f)
    (x : Fin k → Paper.Lattice N) (h : f (fun j=>Paper.position a (x j)) ≠ 0) :
    Function.Injective x := by
  have ht := hf.2 (subset_tsupport _ h)
  intro i j hij
  by_contra he
  rcases lt_or_gt_of_ne he with hh|hh
  · have hlt := ht i j hh
    dsimp only at hlt
    rw [hij] at hlt
    exact (lt_irrefl _) hlt
  · have hlt := ht j i hh
    dsimp only at hlt
    rw [hij] at hlt
    exact (lt_irrefl _) hlt

/-- Exact sampled corrected bilinear word on the true normalized measure,
all orders and both mixed chiral columns of the actual block Z. Terms
on zero-profile configurations contribute zero. No factorized conditional
mark expectation or changed-law path estimate is assumed. -/
theorem literal_timeOrdered_marked_correlation (hEven : Even N.val) (a β : ℝ)
    {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (L : Frames N) (hL : FrameOnSupport N β c L)
    {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z)
    (u : Fin k→Bool) (f : 𝓢(Fin k→Paper.Space,ℂ)) (hf : Paper.TimeOrdered f) :
    Paper.latticeCorrelation (N:=N) a β c Z (fun j=>.bilinear (u j)) f =
       ∑ x : Fin k→Paper.Lattice N, (a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j)) *
        (∑ v : Fin k→Bool,zCoeff Z u v *
           (fockMarkedIntegral N β c L (markRoster N x v) / fockVacuumIntegral N β c L)) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : f (fun j=>Paper.position a (x j))=0
  · simp only [hz,mul_zero,zero_mul]
  · rw [target_mark_expectation_expand N β hc Z hZ u x]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [literal_marked_product_normalized N hEven β hc L hL _
      (markRoster_separated N x v (timeOrdered_nonzero_distinct N a f hf x hz))]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.ordered_mark_expansion
#print axioms Step17Source.Occupied.Marked.markRoster_separated
#print axioms Step17Source.Occupied.Marked.target_bilinear_row
#print axioms Step17Source.Occupied.Marked.target_separated_marked_product_nonmix
#print axioms Step17Source.Occupied.Marked.target_marked_product_expand
#print axioms Step17Source.Occupied.Marked.target_mark_expectation_expand
#print axioms Step17Source.Occupied.Marked.timeOrdered_nonzero_distinct
#print axioms Step17Source.Occupied.Marked.literal_timeOrdered_marked_correlation
