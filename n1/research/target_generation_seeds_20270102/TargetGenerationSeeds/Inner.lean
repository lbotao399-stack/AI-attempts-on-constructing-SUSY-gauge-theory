import TargetGenerationSeeds.Many

/-! Convert a cofinal family of exact fitted slot relations into one relation valid on all separated contexts at a fixed period. All finite expectations use the original common denominator. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {K : Set (I → ℂ)}
def relations (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (v : Bare) (x : I → Bare)
    (S : ℕ → Word X.R → ℂ) (m : ℕ) (r : I → ℂ) : Prop :=
  ∀ (u w : Word X.R) (f : Test), Separate (p m) (u ++ (ι v,f)::w) →
    S m (u ++ (ι v,f)::w) = ∑ j, r j * S m (u ++ (ι (x j),f)::w)

theorem fixed_read (h : IsBare X mix ι) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    {m n : ℕ} {r : I → ℂ} (e : mix m n v = ∑ j, r j • mix m n (x j))
    (u w : Word X.R) (f : Test) (b : Separate (p m) (u ++ (ι v,f)::w)) :
    X.value c β m n (u ++ (ι v,f)::w) =
      ∑ j, r j * X.value c β m n (u ++ (ι (x j),f)::w) := by
  have t : mix m n v = mix m n (∑ j, r j • x j) := by rw [e,map_sum]; simp only [map_smul]
  obtain ⟨L,H⟩ := TargetBareTransport.row_linear hc β n b
  rw [equal_site h t,H,map_sum,map_sum]
  simp only [H,map_smul,smul_eq_mul]

theorem inner (h : IsBare X mix ι) (hc : IsCutoff c)
    (hS : X.CutoffLimit c β φ S) {m : ℕ} (compact : IsCompact K)
    (e : ∃ᶠ n in atTop, ∃ r ∈ K, mix m (φ n) v = ∑ j, r j • mix m (φ n) (x j)) :
    ∃ r ∈ K, relations X ι v x S m r := by
  obtain ⟨r,hr,g⟩ := readings (R := fun n r =>
    mix m (φ n) v = ∑ j, r j • mix m (φ n) (x j)) compact e
  refine ⟨r,hr,?_⟩
  intro u w f b
  exact g _ (fun j n => X.value c β m (φ n) (u ++ (ι (x j),f)::w)) _ _
    (hS _ _ b) (fun j => hS _ _ (TargetBareTransport.insert b _))
    (.of_forall fun n q qe => fixed_read h hc β qe u w f b)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.relations
#print axioms TargetGenerationSeeds.fixed_read
#print axioms TargetGenerationSeeds.inner
