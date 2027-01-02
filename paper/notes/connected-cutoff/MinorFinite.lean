import MinorColumn

/-! # Column bounds from the finite range of word lengths used by a test

At most two new generators occur at each step. The scalar subtraction
of a bilinear uses the unchanged word, including the empty word.
-/
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+} {C : ℝ}

private theorem minor_field_finite (f : Grassmann N →ₗ[ℂ] ℂ)
    (U : GaugeField (N*2)) (x : Lattice N) (m : Field) (w : List (Component N))
    (hf : ∀ v : List (Component N), v.length ≤ w.length + 2 → ‖f (word v)‖ ≤ C) :
    ‖f (latticeField x U m * word w)‖ ≤ minorFieldFactor 1 m * C := by
  cases m with
  | bilinear u =>
    let A := chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))
    have hp (p q : Component N) : ‖f (gluino p * gluino q * word w)‖ ≤ C := by
      rw [mul_assoc]
      exact hf (p :: q :: w) le_rfl
    have hs : (∑ α, ∑ β, ∑ _a : Fin 3, ‖A α β‖ * C) = 6 * C := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.sum_mul,← Finset.mul_sum]
      rw [show (∑ α, ∑ β, ‖A α β‖) = 2 from chiral_sum u]
      push_cast
      ring
    simp only [latticeField,sub_mul,Finset.sum_mul,smul_mul_assoc,one_mul,
      map_sub,map_sum,map_smul,map_nsmul]
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_nsmul ℂ]
    refine (add_le_add (b := 6 * C) ?_
      (nsmul_le_nsmul_right (hf w (Nat.le_add_right _ _)) 6)).trans ?_
    · rw [← hs]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)
    · rw [minorFieldFactor,nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
  | strength ρ σ α =>
    simp only [latticeField,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (fieldStrength_bound U x ρ σ a)).trans
          (hf ((x,α,a) :: w) (Nat.le_succ _))
      _ = _ := by
        simp [minorFieldFactor,nsmul_eq_mul]

private theorem minor_mixed_finite (f : Grassmann N →ₗ[ℂ] ℂ)
    (U : GaugeField (N*2)) (x : Lattice N) (l : Field) (Z : Matrix Field Field ℂ)
    (w : List (Component N))
    (hf : ∀ v : List (Component N), v.length ≤ w.length + 2 → ‖f (word v)‖ ≤ C) :
    ‖f ((∑ m, Z l m • latticeField x U m) * word w)‖ ≤
      (∑ m, ‖Z l m‖ * minorFieldFactor 1 m) * C := by
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (minor_field_finite f U x m w hf) (norm_nonneg _)

theorem minor_column_finite {k : ℕ} (f : Grassmann N →ₗ[ℂ] ℂ)
    (hf : ∀ w : List (Component N), w.length ≤ 2*k → ‖f (word w)‖ ≤ C)
    (U : GaugeField (N*2)) (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    ‖f (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) * C := by
  induction k generalizing f C with
  | zero => simpa [column,word] using hf [] (Nat.zero_le _)
  | succ k ih =>
    let A := ∑ m, Z (l 0) m • latticeField (x 0) U m
    let B := ∑ m, ‖Z (l 0) m‖ * minorFieldFactor 1 m
    have hs (w : List (Component N)) (hw : w.length ≤ 2*k) :
        ‖(f ∘ₗ LinearMap.mulLeft ℂ A) (word w)‖ ≤ B * C :=
      minor_mixed_finite f U (x 0) (l 0) Z w (fun v hv => hf v (by omega))
    have he := ih (C:=B*C) (f ∘ₗ LinearMap.mulLeft ℂ A) hs
      (fun i => x i.succ) (fun i => l i.succ)
    rw [column,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact he.trans_eq (by unfold B; ring)

end
end Paper.Occupied
