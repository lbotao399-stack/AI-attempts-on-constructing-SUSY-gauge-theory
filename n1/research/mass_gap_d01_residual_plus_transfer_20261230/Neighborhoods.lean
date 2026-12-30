import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Bases
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Lattice.Union

/-! One countable collection of supports for all open separation conditions. -/
noncomputable section
namespace MassLift
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Set TopologicalSpace
variable {E : Type*} [TopologicalSpace E]

def CofinalSupports (B : Set (Set E)) : Prop :=
  B.Countable ∧ (∀ S ∈ B, IsCompact S) ∧
    ∀ (K U : Set E), IsCompact K → IsOpen U → K ⊆ U → ∃ L ∈ B, K ⊆ L ∧ L ⊆ U

theorem cofinal_supports (E : Type*) [TopologicalSpace E] [SecondCountableTopology E]
    [LocallyCompactSpace E] [RegularSpace E] : ∃ B : Set (Set E), CofinalSupports B := by
  obtain ⟨b, hb, -, hbasis⟩ := exists_countable_basis E
  let A := {t : Set (Set E) | t.Finite ∧ t ⊆ b}
  have hA : A.Countable := countable_setOf_finite_subset hb
  let B := (fun t : Set (Set E) => closure (⋃₀ t)) '' A
  refine ⟨B ∩ {L | IsCompact L}, (hA.image _).mono inter_subset_left,
    fun _ h => h.2, ?_⟩
  intro K U hK hU hKU
  obtain ⟨V,hV,hKV,hVU,compact⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  let J := {W : Set E // W ∈ b ∧ W ⊆ V}
  have hc : K ⊆ ⋃ j : J, j.val := by
    intro x hx
    obtain ⟨W,hw,hxw,hwv⟩ := hbasis.exists_subset_of_mem_open (hKV hx) hV
    exact mem_iUnion.2 ⟨⟨W,hw,hwv⟩,hxw⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun j : J => j.val)
    (fun j => hbasis.isOpen j.property.1) hc
  let t := (fun j : J => j.val) '' (s : Set J)
  have ht : t ∈ A := ⟨s.finite_toSet.image _, image_subset_iff.2 fun j _ => j.property.1⟩
  have hv : ⋃₀ t ⊆ V := sUnion_subset fun W hW => by
    obtain ⟨j, -, rfl⟩ := hW
    exact j.property.2
  have hl := closure_mono hv
  refine ⟨closure (⋃₀ t), ⟨⟨t,ht,rfl⟩,compact.of_isClosed_subset isClosed_closure hl⟩,
    ?_, hl.trans hVU⟩
  exact hs.trans (by rw [show ⋃₀ t = ⋃ j ∈ s, (j : J).val by simp [t]]; exact subset_closure)

variable {k : ℕ} {B : Set (Set E)}

/-- This includes empty supports. A single open relation covers both
ordinary separation and separation modulo a fixed lattice. -/
theorem thicken_finite (b : CofinalSupports B) {U : Set E} {R : Set (E × E)}
    (hu : IsOpen U) (hr : IsOpen R) (S : Fin k → Set E) (hs : ∀ i, IsCompact (S i))
    (h : ∀ i, S i ⊆ U) (sep : ∀ i j, i < j → S i ×ˢ S j ⊆ R) :
    ∃ K : Fin k → B, (∀ i, S i ⊆ (K i).val) ∧ (∀ i, (K i).val ⊆ U) ∧
      ∀ i j, i < j → (K i).val ×ˢ (K j).val ⊆ R := by
  have two (i j : Fin k) : ∃ A C : Set E,
      IsOpen A ∧ IsOpen C ∧ S i ⊆ A ∧ S j ⊆ C ∧ (i < j → A ×ˢ C ⊆ R) := by
    by_cases hij : i < j
    · obtain ⟨A,C,ha,hc,ia,jc,e⟩ := generalized_tube_lemma (hs i) (hs j) hr (sep i j hij)
      exact ⟨A,C,ha,hc,ia,jc,fun _ => e⟩
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun e => (hij e).elim⟩
  choose A C ha hc ia jc e using two
  let W (i : Fin k) := U ∩ (⋂ j, A i j) ∩ (⋂ j, C j i)
  have hw (i) : IsOpen (W i) :=
    (hu.inter (isOpen_iInter_of_finite (ha i))).inter (isOpen_iInter_of_finite fun j => hc j i)
  have sw (i) : S i ⊆ W i :=
    subset_inter (subset_inter (h i) (subset_iInter (ia i))) (subset_iInter fun j => jc j i)
  choose K hk sk kw using fun i => b.2.2 (S i) (W i) (hs i) (hw i) (sw i)
  refine ⟨fun i => ⟨K i,hk i⟩, sk, fun i x hx => (kw i hx).1.1, ?_⟩
  intro i j hij p hp
  exact e i j hij ⟨mem_iInter.1 (kw i hp.1).1.2 j, mem_iInter.1 (kw j hp.2).2 i⟩

#print axioms MassLift.CofinalSupports
#print axioms MassLift.cofinal_supports
#print axioms MassLift.thicken_finite

end MassLift
end
