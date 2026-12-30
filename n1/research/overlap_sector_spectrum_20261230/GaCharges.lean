import GaPhase

/-!
# From the charged generating family to the sign of the bilinear
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}

theorem extend_labels (r : Charges T M V k γ) {X : T.L} (h : X ∈ M) :
    T.star X ∈ M ∧ T.par X ∈ M ∧ γ X ∈ M ∧
    γ (γ (γ (γ X))) = X ∧ γ (T.star X) = T.star (γ X) := by
  rw [r.span] at h
  induction h using Submodule.span_induction with
  | mem X e =>
    obtain ⟨i,rfl⟩ := e
    have a := star_label r i
    have t : V i ∈ M := by rw [r.span]; exact Submodule.subset_span (Set.mem_range_self i)
    refine ⟨a.1,r.parity i,?_,?_,a.2⟩
    · rw [r.phase]
      exact M.smul_mem _ t
    · simp only [r.phase,map_smul,smul_smul]
      rw [show ∀ x : ℂ, x * x * x * x = x ^ 4 from fun x => by ring,phase_four,one_smul]
  | zero => simp only [map_zero,M.zero_mem,and_self]
  | add x y _ _ i j =>
    obtain ⟨a,b,c,d,e⟩ := i
    obtain ⟨f,g,m,n,p⟩ := j
    simp only [map_add,d,n,e,p]
    exact ⟨M.add_mem a f,M.add_mem b g,M.add_mem c m,by trivial,by trivial⟩
  | smul t x _ i =>
    obtain ⟨a,b,c,d,e⟩ := i
    simp only [map_smul,map_smulₛₗ,d,e,RingHom.id_apply]
    exact ⟨M.smul_mem _ a,M.smul_mem _ b,M.smul_mem _ c,by trivial,by trivial⟩

theorem charges : ChargeClaim := by
  intro T M ι V k γ r
  have a := weight r r.bilinear
  have e (X : T.L) (h : X ∈ M) := extend_labels r h
  refine ⟨⟨fun X h => (e X h).1,fun X h => (e X h).2.1⟩,
    ⟨fun X h => (e X h).2.2.1,fun X h => (e X h).2.2.2.1⟩,
    fun X h => (e X h).2.2.2.2,a.1,?_⟩
  rw [a.2,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,Complex.I_sq,neg_one_smul]

#print axioms SectorSymmetry.extend_labels
#print axioms SectorSymmetry.charges
end SectorSymmetry
