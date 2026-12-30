import SelectedSector.Orthogonal

/-! The single Cartan test in the moving highest spaces. Subsequence
compactness of the unit sphere suffices. No limiting Grassmannian
and no convergence rate of the physical null graphs are required. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Z B : Submodule ℂ E}

structure Transport (Z B : Submodule ℂ E) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : ℕ → E →ₗ[ℂ] H
  inj : ∀ n, Function.Injective (T n)
  sub : B ≤ Z
  closed : Submodule ℂ H
  exacts : Submodule ℂ H
  free : ∀ u : ℕ → H, (∀ n, u n ∈ Z.map (T n)) → (∀ n, ‖u n‖ = 1) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, Tendsto (u ∘ φ) atTop (𝓝 x) → x ∈ closed
  lift : ∀ x ∈ exacts, ∃ v : ℕ → H, (∀ n, v n ∈ B.map (T n)) ∧ Tendsto v atTop (𝓝 x)
  shell : H →ₗ[ℂ] H
  small : ∀ u : ℕ → H, (∀ n, u n ∈ Z.map (T n)) → (∀ n, ‖u n‖ = 1) →
    ∃ v : ℕ → H, (∀ n, v n ∈ B.map (T n)) ∧
      Tendsto (fun n => v n - shell (u n)) atTop (𝓝 0)

variable (D : Transport Z B H)

omit [FiniteDimensional ℂ H] in
theorem Transport.orthogonal {u : ℕ → H} {a : H} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (e : Tendsto (u ∘ φ) atTop (𝓝 a))
    (ho : ∀ n, u n ∈ (B.map (D.T n))ᗮ) (x : H) (hx : x ∈ D.exacts) :
    ⟪a,x⟫_ℂ = 0 := by
  obtain ⟨v,hv,ht⟩ := D.lift x hx
  exact annihilate hφ e ho hv (ht.comp hφ.tendsto_atTop)

theorem Transport.image {u : ℕ → H} {a : H} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (e : Tendsto (u ∘ φ) atTop (𝓝 a))
    (hu : ∀ n, u n ∈ Z.map (D.T n) ∧ ‖u n‖ = 1 ∧ u n ∈ (B.map (D.T n))ᗮ) :
    ⟪a,D.shell a⟫_ℂ = 0 := by
  obtain ⟨v,hv,ht⟩ := D.small u (fun n => (hu n).1) (fun n => (hu n).2.1)
  have hs := (D.shell.continuous_of_finiteDimensional.tendsto a).comp e
  have he := (ht.comp hφ.tendsto_atTop).add hs
  simp only [Function.comp_def,sub_add_cancel,zero_add] at he
  exact annihilate hφ e (fun n => (hu n).2.2) hv he

theorem Transport.rigid {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x ∈ D.closed, D.shell x - c • x ∈ D.exacts) : Z ≤ B := by
  by_contra hn
  obtain ⟨u,a,φ,ha,hφ,e,hu⟩ := moving_vector D.T D.inj D.sub hn
  have hz := D.free u (fun n => (hu n).1) (fun n => (hu n).2.1) φ hφ a e
  have he := D.orthogonal hφ e (fun n => (hu n).2.2) _ (h a hz)
  rw [inner_sub_right,D.image hφ e hu,inner_smul_right,inner_self_eq_norm_sq_to_K,ha] at he
  exact hc (by simpa using he)

#print axioms XuGap.SelectedSector.Transport
#print axioms XuGap.SelectedSector.Transport.orthogonal
#print axioms XuGap.SelectedSector.Transport.image
#print axioms XuGap.SelectedSector.Transport.rigid
end XuGap.SelectedSector
