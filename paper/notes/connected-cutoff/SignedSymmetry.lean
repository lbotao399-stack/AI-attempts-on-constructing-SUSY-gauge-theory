import ColourWord

/-! # Permutation symmetry of signed mass insertions

Every colour pair is even. The signed pair therefore belongs to the
centre of the Grassmann algebra, including at repeated sites.
-/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+}

theorem signedPair_central (p : Lattice N × Bool) :
    signedPair p ∈ Central (Component N) := by
  refine Subalgebra.mem_center_iff.mpr fun Y => ?_
  rw [signedPair_colours,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => colourPair_commute (p,a) Y

theorem signedPair_product_perm {j : ℕ} (v : Fin j → Lattice N × Bool)
    (e : Equiv.Perm (Fin j)) :
    (List.ofFn fun i => signedPair ((v ∘ e) i)).prod =
      (List.ofFn fun i => signedPair (v i)).prod := by
  let F : Fin j → Central (Component N) := fun i =>
    ⟨signedPair (v i),signedPair_central (v i)⟩
  have h : (List.ofFn fun i => F (e i)).prod = (List.ofFn F).prod := by
    rw [Fin.prod_ofFn,Fin.prod_ofFn]
    exact Equiv.prod_comp e F
  have h' := congrArg (fun z : Central (Component N) => (z : Grassmann N)) h
  simp only [SubmonoidClass.coe_list_prod,List.map_ofFn] at h'
  exact h'

end
end Paper.Occupied
