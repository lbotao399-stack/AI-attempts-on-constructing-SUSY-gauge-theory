import SignedRows.TableSum

/-! Finite class vectors form a cofinal family of boxes on the occurrence set. Zero occurrences are included. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open Filter ActualWickTablePolynomial851
variable {n : ℕ} {Y : Type} [LinearOrder Y]

def box (n : ℕ) (u : Finset ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => u)

theorem box_limit (n : ℕ) : Tendsto (box n) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  let u := s.biUnion fun τ => Finset.univ.image τ
  filter_upwards [eventually_ge_atTop u] with t h
  intro τ ht
  apply Fintype.mem_piFinset.mpr
  exact fun i => h (Finset.mem_biUnion.mpr
    ⟨τ,ht,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

theorem box_sum (f : (Fin n → ℕ) → ℂ) (u : Finset ℕ) :
    ∑ τ ∈ box n u, f τ = ∑ τ : Fin n → ↥u, f (fun i => (τ i).val) := by
  symm
  refine Finset.sum_bij (fun τ _ i => (τ i).val) ?_ ?_ ?_ ?_
  · exact fun τ _ => Fintype.mem_piFinset.mpr (fun i => (τ i).property)
  · intro τ _ σ _ he
    exact funext fun i => Subtype.ext (congrFun he i)
  · intro τ ht
    exact ⟨fun i => ⟨τ i,Fintype.mem_piFinset.mp ht i⟩,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem finite_classes (O : Fin n → List Y) (a : Fin n → Y → ℕ → ℂ)
    (c : Fin n → Fin n → ℕ → ℂ) (u : Finset ℕ) (hu : u.Nonempty) (y : Finset Y) :
    (∑ τ ∈ box n u, actualTableRead O (openClass a τ) (pairClass c τ) (List.finRange n) y) =
    actualTableRead O (fun i l => ∑ k ∈ u, a i l k)
      (fun i j => ∑ k ∈ u, c i j k) (List.finRange n) y := by
  letI : Nonempty ↥u := hu.to_subtype
  rw [box_sum]
  have eq := table_classes O (fun i l (k : ↥u) => a i l k.val)
    (fun i j (k : ↥u) => c i j k.val) (List.finRange n) (List.nodup_finRange n) (by simp) y
  have reduce (f : ℕ → ℂ) : (∑ k : ↥u, f k.val) = ∑ k ∈ u, f k := u.sum_attach f
  unfold openClass pairClass at eq ⊢
  simp only [reduce, Subtype.ext_iff] at eq
  exact eq

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.box
#print axioms XuGap.SignedRows.box_limit
#print axioms XuGap.SignedRows.box_sum
#print axioms XuGap.SignedRows.finite_classes
