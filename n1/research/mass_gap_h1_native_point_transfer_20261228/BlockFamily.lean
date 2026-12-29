import D4Bridge.HullProjection

/-! Choose whole independent blocks, allowing arbitrary multiplicity and different index sets on different blocks. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {I V : Type} {J : I → Type} [AddCommGroup V] [Module ℂ V]
def blockSlots (J : I → Type) (s : Set I) : Set (Σ i, J i) := Sigma.fst ⁻¹' s

def blockVectors (b : ∀ i, J i → V) (p : Σ i, J i) := b p.1 p.2

def blockSpan (b : ∀ i, J i → V) (s : Set I) : Submodule ℂ V :=
  Submodule.span ℂ (blockVectors b '' blockSlots J s)

theorem block_inclusion (b : ∀ i, J i → V) {s : Set I} {i : I} (hi : i ∈ s) :
    Submodule.span ℂ (range (b i)) ≤ blockSpan b s := by
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨i,j⟩,hi,rfl⟩

theorem block_single (b : ∀ i, J i → V) (i : I) :
    blockSpan b {i} = Submodule.span ℂ (range (b i)) := by
  refine le_antisymm (Submodule.span_mono ?_) (block_inclusion b rfl)
  rintro _ ⟨⟨k,j⟩,hk,rfl⟩
  change k = i at hk
  subst k
  exact ⟨j,rfl⟩

theorem block_independent {b : ∀ i, J i → V} (i : I) (hi : LinearIndependent ℂ (b i)) :
    LinearIndepOn ℂ (blockVectors b) (blockSlots J {i}) := by
  let e : J i → blockSlots J {i} := fun j => ⟨⟨i,j⟩,rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have eq : (Sigma.mk i a : Σ i, J i) = ⟨i,b⟩ := congrArg Subtype.val h
      simpa using eq
    · rintro ⟨⟨k,j⟩,hk⟩
      change k = i at hk
      subst k
      exact ⟨j,rfl⟩
  exact (linearIndependent_equiv (Equiv.ofBijective e he)).mp hi

theorem block_maximal (b : ∀ i, J i → V) :
    ∃ s : Set I, Maximal (fun s => LinearIndepOn ℂ (blockVectors b) (blockSlots J s)) s := by
  let t := {s : Set I | LinearIndepOn ℂ (blockVectors b) (blockSlots J s)}
  apply zorn_le₀ t
  intro c hc ch
  refine ⟨⋃₀ c,?_,fun w hw => subset_sUnion_of_mem hw⟩
  have hs : blockSlots J (⋃₀ c) = ⋃ s ∈ c, blockSlots J s := by
    ext x
    simp [blockSlots]
  change LinearIndepOn ℂ (blockVectors b) (blockSlots J _)
  rw [hs]
  apply linearIndepOn_biUnion_of_directed _ (fun a ha => hc ha)
  intro x hx y hy
  obtain ⟨z,hz,hx',hy'⟩ := ch.directedOn x hx y hy
  exact ⟨z,hz,Set.preimage_mono hx',Set.preimage_mono hy'⟩

#print axioms XuGap.NativeSchwartz.blockSlots
#print axioms XuGap.NativeSchwartz.blockVectors
#print axioms XuGap.NativeSchwartz.blockSpan
#print axioms XuGap.NativeSchwartz.block_inclusion
#print axioms XuGap.NativeSchwartz.block_single
#print axioms XuGap.NativeSchwartz.block_independent
#print axioms XuGap.NativeSchwartz.block_maximal
end XuGap.NativeSchwartz
