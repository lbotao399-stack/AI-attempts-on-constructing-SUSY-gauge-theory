import TwnPrefix

/-!
# One conull set for all vacuum words, including unrestricted Schwartz tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {F G : Sector T}

def decode {B : Set T.L} {A : Set Test} (p : List (B × A)) : List (T.L × Test) :=
  p.map fun b => (b.1.val,b.2.val)

theorem extend_word (f : Fields F.theory) (g : Fields G.theory)
    {A : Set Test} {B : Set T.L} (d : Dense A) (b : Submodule.span ℂ B = ⊤)
    (e : ∀ p : List (B × A), vev F.theory (decode p) = vev G.theory (decode p))
    (l : List (T.L × Test)) : vev F.theory l = vev G.theory l := by
  suffices ∀ p : List (B × A),
      vev F.theory (decode p ++ l) = vev G.theory (decode p ++ l) from this []
  induction l with
  | nil => simpa using e
  | cons q l ih =>
    intro p
    apply insert_extend f g d b (decode p) l _ q.1 q.2
    intro V hV u hu
    let j : B × A := (⟨V,hV⟩,⟨u,hu⟩)
    have a : decode (p ++ [j]) = decode p ++ [(V,u)] :=
      List.map_append (f := fun b : B × A => (b.1.val,b.2.val)) (l₁ := p) (l₂ := [j])
    have k := ih (p ++ [j])
    rw [a,List.append_assoc] at k
    exact k

variable {C : Central T} {P Q : C.Λ → Sector T}

theorem ae_reading (f : Fibres C P) (g : Fibres C Q)
    (l : List (T.L × Test)) (h : ∀ t ∈ l, HasCompactSupport t.2) :
    ∀ᵐ a ∂C.μ, vev (P a).theory l = vev (Q a).theory l := by
  letI := C.prob
  obtain ⟨i,r⟩ := f.value l h
  obtain ⟨j,s⟩ := g.value l h
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => i.integrableOn) (fun _ _ _ => j.integrableOn)
    (fun E hE _ => (r E hE).trans (s E hE).symm)

theorem readings_unique (h : LabelSpaces T) (f : Fibres C P) (g : Fibres C Q) :
    ∀ᵐ a ∂C.μ, ∀ l, vev (P a).theory l = vev (Q a).theory l := by
  obtain ⟨B,cB,b⟩ := labels_span h
  obtain ⟨A,mA,cA,d⟩ := dense_part compact_separable
  letI := cA.to_subtype
  letI := cB.to_subtype
  have many : ∀ᵐ a ∂C.μ, ∀ p : List (B × A),
      vev (P a).theory (decode p) = vev (Q a).theory (decode p) := by
    rw [ae_all_iff]
    intro p
    refine ae_reading f g (decode p) ?_
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact mA j.2.property
  filter_upwards [f.fields,g.fields,many] with a hf hg e
  exact extend_word (F := P a) (G := Q a) hf hg (test_dense d) b e

#print axioms ReconstructedSectors.decode
#print axioms ReconstructedSectors.extend_word
#print axioms ReconstructedSectors.ae_reading
#print axioms ReconstructedSectors.readings_unique
end ReconstructedSectors
