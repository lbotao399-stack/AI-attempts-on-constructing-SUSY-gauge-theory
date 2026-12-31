import ChargeLimit.MinorTriangular

/-! A dimension-independent bound for arbitrary complex linear
insertions. It includes coincident directions and words longer
than the dimension. The products keep their given order. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

def initial (v : ℕ → Vector N) (k : ℕ) : Grassmann N :=
  (List.ofFn fun i : Fin k => field N (v i.val)).prod

lemma initial_succ (v : ℕ → Vector N) (k : ℕ) :
    initial v (k+1) = initial v k * field N (v k) := by
  rw [initial,List.ofFn_succ_last,List.prod_append,List.prod_singleton]
  rfl

theorem normal_form (v : ℕ → Vector N) (k : ℕ) :
    ∃ l z, covers N k l ∧ l.length ≤ k ∧ ‖z‖ ≤ ∏ i : Fin k, ‖v i.val‖ ∧
      initial v k = (z:ℂ) • blade (basis v) l := by
  induction k with
  | zero =>
    refine ⟨[],1,fun _ hi => (Nat.not_lt_zero _ hi).elim,le_rfl,by simp,?_⟩
    simp [initial,blade,word]
  | succ k ih =>
    obtain ⟨l,c,hl,hl',hc,he⟩ := ih
    obtain ⟨m,d,hm,hm',hd,hf⟩ := advance v k l hl
    refine ⟨m,c*d,hm,hm'.trans (Nat.succ_le_succ hl'),?_,?_⟩
    · rw [norm_mul,Fin.prod_univ_castSucc]
      exact mul_le_mul hc hd (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [initial_succ,he,smul_mul_assoc,hf,smul_smul]

lemma value_smul (A : FieldOp N) (c : ℂ) (X : Grassmann N) :
    value A (c • X) = c * value A X := by
  rw [value,value,mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]

theorem hadamard {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1)
    {k : ℕ} (v : Fin k → Vector N) :
    ‖value A (List.ofFn fun i => field N (v i)).prod‖ ≤ ∏ i, ‖v i‖ := by
  let f (n : ℕ) := if hn : n < k then v ⟨n,hn⟩ else 0
  have hf (i : Fin k) : f i.val = v i := dif_pos i.isLt
  obtain ⟨l,z,_,_,hz,he⟩ := normal_form f k
  simp only [initial,hf] at he hz
  rw [he,value_smul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z)
    (unitary_words ha h (unit_orthogonal (basis f)) l)).trans hz

theorem products {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1)
    (v : List (Vector N)) :
    ‖value A (v.map (field N)).prod‖ ≤ (v.map (fun x => ‖x‖)).prod := by
  have hv := hadamard ha h v.get
  rw [← Fin.prod_ofFn] at hv
  rw [← List.ofFn_get v,List.map_ofFn,List.map_ofFn]
  exact hv

end ChargeLimit.Minor
