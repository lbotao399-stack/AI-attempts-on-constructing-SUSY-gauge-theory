import StripBound.Dual

/-! Uniform comparison for the actual means, with no tied-scalar assumption. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
open MassLift
variable {R : Renormalization tr} {z₀ : Scalar}
theorem enlarge (g : Conventions D) (ha : ∀ V ∈ A, V ∈ D.G) :
    ∃ B : Finset Label, A ⊆ B ∧ Family D B := by
  classical
  choose! O ho using g.orbit
  refine ⟨A.biUnion O,?_,?_,?_⟩
  · exact fun V hV => Finset.mem_biUnion.2 ⟨V,hV,(ho V (ha _ hV)).1⟩
  · intro V hv
    obtain ⟨W,hw,e⟩ := Finset.mem_biUnion.mp hv
    exact (ho W (ha _ hw)).2.1 V e
  · intro μ V hv
    obtain ⟨W,hw,e⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨W,hw,(ho W (ha _ hw)).2.2 μ V e⟩

theorem recenter_both (l : Leaves R z₀ D) : MassComparison R (MassLift.mean R) D.mean := by
  intro A k ρ ε ha hε
  obtain ⟨B,sub,f⟩ := enlarge (D := D) l.conventions ha
  obtain ⟨_,r,_,bound⟩ := word_bounds l.grid l.conventions l.translation l.reflection
    l.filled l.mass B f.ok f.close k ρ ε hε
  obtain ⟨t,base⟩ := l.mass A k ρ ε ha hε
  refine ⟨max r t,?_⟩
  filter_upwards [bound,base] with i hi hb η hη
  obtain ⟨K,hk,hh⟩ := hi.2
  let M := K + 1
  have hm : 0 ≤ M := by dsimp [M]; linarith
  let e := min 1 (η / (1+2*M)^k)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [hh,hb e he] with N hN h' w hw
  have gap : ∀ u, u.Sublist w → ‖wordVal R z₀ i N u - wordVal D.R D.z i N u‖ ≤ e :=
    fun u hu => h' u ((hw.sublist hu).mono (le_max_right _ _) (Set.Subset.refl _))
  have both : ∀ u, u.Sublist w →
      ‖wordVal R z₀ i N u‖ ≤ M ∧ ‖wordVal D.R D.z i N u‖ ≤ M := by
    intro u hu
    have h := (hw.sublist hu).mono (le_max_left _ _) (Set.Subset.refl _)
    have z := hN u ⟨h.len,fun p hp => sub (h.label p hp),h.supp,h.norm,h.sep⟩
    have g := (gap u hu).trans (min_le_left _ _)
    exact ⟨z.trans (by unfold M;linarith),by
      rw [norm_sub_rev] at g
      have u' := (norm_sub_norm_le (wordVal D.R D.z i N u) _).trans g
      unfold M; linarith⟩
  refine (recenter_step hm he.le gap both).trans ?_
  have p : 1 ≤ 1+2*M := by linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p hw.len) he.le).trans
    ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))

#print axioms StripBound.enlarge
#print axioms StripBound.recenter_both

end StripBound
end
