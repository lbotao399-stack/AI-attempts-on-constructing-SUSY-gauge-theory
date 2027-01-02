import OddMixture

/-! # Mixing of ordered bilinear columns

The two chiralities are chosen independently at each position. Only complex
scalars pass through the factors, so repeated sites are allowed.
-/
namespace Paper.Occupied
open ConnectedCutoff

private theorem ordered_bilinear_sum {A : Type*} [Semiring A] [Algebra ℂ A]
    {j : ℕ} (z : Fin j → Bool → ℂ) (F : Fin j → Bool → A) :
    (List.ofFn fun i => ∑ b : Bool, z i b • F i b).prod =
      ∑ b : Fin j → Bool, (∏ i, z i (b i)) • (List.ofFn fun i => F i (b i)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => z i.succ) (fun i => F i.succ),
      Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    simp [List.ofFn_succ, Fin.consEquiv, Fin.prod_univ_succ]

theorem bilinear_column_expand {N : ℕ+} {j : ℕ} (V : GaugeField (N*2))
    (x : Fin j → Lattice N) (u : Fin j → Bool) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j a, Z (.bilinear b) (.strength i j a) = 0) :
    column x (fun i => .bilinear (u i)) Z V =
      ∑ b : Fin j → Bool, (∏ i, Z (.bilinear (u i)) (.bilinear (b i))) •
        (List.ofFn fun i => latticeField (x i) V (.bilinear (b i))).prod := by
  have he : (fun i => ∑ a, Z (.bilinear (u i)) a • latticeField (x i) V a) =
      (fun i => ∑ b : Bool, Z (.bilinear (u i)) (.bilinear b) •
        latticeField (x i) V (.bilinear b)) := by
    funext i
    calc
      _ = ∑ a ∈ Finset.univ.image Field.bilinear,
          Z (.bilinear (u i)) a • latticeField (x i) V a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        cases a with
        | bilinear b => exact (ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)).elim
        | strength p q a => rw [hZ, zero_smul]
      _ = _ := by
        have hinj : Function.Injective Field.bilinear := fun _ _ h => Field.bilinear.inj h
        rw [Finset.sum_image hinj.injOn]
  unfold column
  rw [he]
  exact ordered_bilinear_sum (fun i b => Z (.bilinear (u i)) (.bilinear b))
    (fun i b => latticeField (x i) V (.bilinear b))

end Paper.Occupied
