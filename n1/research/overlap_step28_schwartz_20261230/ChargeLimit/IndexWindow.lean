import Paper.Partition

/-! A simultaneous window for the Wilson cutoff and the mod-four
index theorem on the doubled gauge lattice, uniform in the coupling.
The anti-periodic phases in the final application are the literal
`opposite` cut of the article. -/
noncomputable section
open Paper
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Finite

def IndexWindow (N : ℕ+) (c : SU2 → ℝ) : Prop :=
  ∀ β : ℝ, ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
    Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4 * j

def Narrow (c : SU2 → ℝ) (ε : ℝ) : Prop :=
  ∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ ε

lemma nonzero_plaquettes {N : ℕ+} {c : SU2 → ℝ} {ε : ℝ} (h : Narrow c ε)
    {β : ℝ} {U : GaugeField N} (hu : wilsonWeight β c U ≠ 0) :
    ∀ x i j, i ≠ j → ‖(plaquette U x i j).val - 1‖ ≤ ε := by
  have he (x : Lattice N) (i j : Fin 4) (hij : i < j) : size (plaquette U x i j) ≤ ε := by
    apply h
    have hn := (Finset.prod_ne_zero_iff.mp hu) (x,i,j) (Finset.mem_univ _)
    rw [if_pos hij] at hn
    exact right_ne_zero_of_mul hn
  intro x i j hij
  rcases lt_or_gt_of_ne hij with ht | ht
  · exact he x i j ht
  rw [plaquette_flip]
  exact (size_inv _).le.trans (he x j i ht)

theorem windows : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
    ∀ (c : SU2 → ℝ), Narrow c ε → ∀ M : ℕ+, IndexWindow (M*2*B) c := by
  obtain ⟨B₀,hB⟩ := Paper.index_multiple
  refine ⟨B₀,fun B hb => ?_⟩
  obtain ⟨ε,he,hε⟩ := hB B hb
  exact ⟨ε,he,fun _ hc M _ U hu => hε M _ U (nonzero_plaquettes hc hu)⟩

end ChargeLimit.Finite
