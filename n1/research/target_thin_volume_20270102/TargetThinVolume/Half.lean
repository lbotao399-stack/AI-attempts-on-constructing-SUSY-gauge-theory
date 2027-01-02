import TargetThinVolume.Blend

/-! The original periodic positivity axiom already supplies the inequality at a wall once its three placements have been expressed by the corresponding half words. Only moduli have to agree. -/

namespace TargetThinVolume
noncomputable section
open Filter Topology TargetReconstruction TargetGenerationWords TargetThinQuotient
open scoped ComplexConjugate BigOperators
open TargetReconstruction.Periodic
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ → ℝ}
  {S : ℕ → Word V → ℂ} {o : Ops V} {n : ℕ} {i : ℕ}
def halves (o : Ops V) (d : ℝ) (S : Word V → ℂ) (z x y : ℝ) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → Word V) (a b : Fin n → ℂ),
    (∀ k, Separate d (u k) ∧ ∀ e ∈ u k, ∀ t ∈ tsupport e.2,
      -(d / 2) < t 3 ∧ t 3 < 0) ∧
    (∀ k, Reflected o (u k) (v k)) ∧
    z = ‖matrix (fun k l => S (v k ++ u l)) a b‖ ∧
    x = ‖matrix (fun k l => S (v k ++ u l)) a a‖ ∧
    y = ‖matrix (fun k l => S (v k ++ u l)) b b‖

theorem square (p : PeriodicLaws o d S) {z x y : ℝ}
    (h : halves o (d i) (S i) z x y) : z ^ 2 ≤ x * y := by
  obtain ⟨n,u,v,a,b,l,r,rfl,rfl,rfl⟩ := h
  let M := fun k j => S i (v k ++ u j)
  apply WordN.schwarz (v := matrix M b a)
  intro c e
  rw [← blend]
  obtain ⟨t,q,f⟩ := p.positive i n (mix a b c e) u v l r
  unfold matrix
  rw [f,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨q,rfl⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.halves
#print axioms TargetThinVolume.square
