import StripBound.Reflect

/-! A single limit evaluation for each fixed box, with separate constants for each family. -/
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
variable {P : Programme} {z₀ : ℕ → ℕ → Label → Test → ℂ}
structure Inputs (R : Renormalization tr) (z₀ : ℕ → ℕ → Label → Test → ℂ)
    (D : Notes tr) : Prop extends Leaves R z₀ D where
  seam : SeamTranslation D
  many : ManyFields D

structure Budget (D : Notes tr) (A : Finset Label) where
  C : ℝ
  K : ℕ
  r : ℕ
  large : 1 ≤ C
  family : Family D A
  late : ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
    Settled D A i 𝒰 ∧ LocalPrice D A C K r i 𝒰 ∧
      Rules A D.a₀ (tr.side i) D.θ (sizeAt D i 𝒰)

theorem budget {R : Renormalization tr} (e : Inputs R z₀ D)
    (f : Family D A) : Nonempty (Budget D A) := by
  obtain ⟨C,K,r,hC,h⟩ := readings e.many f.ok
  refine ⟨⟨C,K,r,hC,f,?_⟩⟩
  filter_upwards [h,e.seam,e.reflection] with i hi hs hr 𝒰 hu
  obtain ⟨a,b⟩ := hi 𝒰 hu
  exact ⟨a,b,closed_rules e.conventions f hs hr a hu⟩

def Admissible (D : Notes tr) (ℓ : ℝ) :=
  0 < ℓ ∧ ∀ᶠ i in atTop, ∃ H, Width D.a₀ (tr.side i) ℓ H

theorem large_width (g : Grid D) (x : ℝ) : ∃ ℓ, x < ℓ ∧ Admissible D ℓ := by
  obtain ⟨m,hm,h⟩ := g.cells (max 0 x)
  have hm₀ := lt_of_le_of_lt (le_max_left _ _) hm
  have hm₁ := lt_of_le_of_lt (le_max_right _ _) hm
  refine ⟨2*m*D.a₀,by linarith,by linarith,?_⟩
  filter_upwards [h,tr.side_lim.eventually (eventually_gt_atTop 0)] with i hi hp
  obtain ⟨H,e⟩ := hi
  refine ⟨H,by linarith,?_,⟨m,rfl⟩,e⟩
  by_contra! hH
  have eq : H = 0 := by omega
  simp [eq] at e
  linarith

theorem Family.union {A' : Finset Label} [DecidableEq Label] (g : Family D A)
    (g' : Family D A') : Family D (A ∪ A') where
  ok V hv := (Finset.mem_union.1 hv).elim (g.ok V) (g'.ok V)
  close μ V hv := Finset.mem_union.2 <|
    (Finset.mem_union.1 hv).imp (g.close μ V) (g'.close μ V)

#print axioms StripBound.Inputs
#print axioms StripBound.Budget
#print axioms StripBound.budget
#print axioms StripBound.Admissible
#print axioms StripBound.large_width
#print axioms StripBound.Family.union

end StripBound
end
