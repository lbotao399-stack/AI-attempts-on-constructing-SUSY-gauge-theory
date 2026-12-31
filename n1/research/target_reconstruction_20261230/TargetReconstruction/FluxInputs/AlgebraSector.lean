import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.Identities
import TargetReconstruction.TargetLabels.Wightman

namespace TargetReconstruction.Flux
open MeasureTheory Paper
noncomputable section
set_option maxHeartbeats 400000

namespace Algebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

def valid : Set (Test × Test) := {p | ∃ τ ρ r : ℝ, 0 ≤ τ ∧ 0 ≤ ρ ∧ τ + 2 * ρ < r ∧
  IsProfile τ r p.1 ∧ ∀ x ∈ tsupport p.2, ‖x‖ ≤ ρ}
abbrev Pairs := ↥valid

instance : TopologicalSpace.SeparableSpace Pairs := by
  letI := SectorIdentity.test_separable
  haveI := IsUniformAddGroup.uniformity_countably_generated (α := Test)
  haveI := UniformSpace.secondCountable_of_separable Test
  infer_instance

def lengths : Fin 3 → ℕ := ![2,2,1]

def labels (o : Ops V) (J v : V) (D : Module.End ℂ V) :
    ∀ i : Fin 3, Fin (lengths i) → V :=
  Fin.cons ![J,v] (Fin.cons ![o.par v,J] (Fin.cons ![D v] (fun i => Fin.elim0 i)))

def tests : ∀ i : Fin 3, Fin (lengths i) → Pairs → Test :=
  let a := fun p : Pairs => p.val.1
  let b := fun p : Pairs => p.val.2
  Fin.cons ![a,b] (Fin.cons ![b,a] (Fin.cons ![b] (fun i => Fin.elim0 i)))

/-- Each test in the three words is a projection of the parameter. -/
theorem tests_cont (i : Fin 3) (j : Fin (lengths i)) : Continuous (tests i j) := by
  have hc : Continuous (fun p : Pairs => p.val) := continuous_subtype_val
  fin_cases i <;> simp [lengths] at j <;> fin_cases j <;>
    first | exact hc.fst | exact hc.snd

/-- The three words encode the graded commutator and the variation. -/
theorem words (J v : V) (D : Module.End ℂ V) (p : Pairs) (ψ : T.domain) :
    (∑ i : Fin 3, (![1,-1,-1] : Fin 3 → ℂ) i •
      T.word (List.ofFn fun j => (labels o J v D i j, tests i j p)) ψ) = 0 ↔
    T.field J p.val.1 (T.field v p.val.2 ψ) -
      T.field (o.par v) p.val.2 (T.field J p.val.1 ψ) = T.field (D v) p.val.2 ψ := by
  rw [Fin.sum_univ_three]
  change (1 : ℂ) • T.field J p.val.1 (T.field v p.val.2 ψ) +
    (-1 : ℂ) • T.field (o.par v) p.val.2 (T.field J p.val.1 ψ) +
    (-1 : ℂ) • T.field (D v) p.val.2 ψ = 0 ↔ _
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero]

/-- The commutator identity extends linearly from a spanning family of labels. -/
theorem extend (W : Wightman o T) {b : ℕ → V} (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (J : V) (D : Module.End ℂ V) (p : Pairs) (ψ : T.domain)
    (h : ∀ n, T.field J p.val.1 (T.field (b n) p.val.2 ψ) -
      T.field (o.par (b n)) p.val.2 (T.field J p.val.1 ψ) = T.field (D (b n)) p.val.2 ψ)
    (v : V) : T.field J p.val.1 (T.field v p.val.2 ψ) -
      T.field (o.par v) p.val.2 (T.field J p.val.1 ψ) = T.field (D v) p.val.2 ψ := by
  let C := T.field J p.val.1
  let L := C.comp (W.labelMap p.val.2 ψ) - (W.labelMap p.val.2 (C ψ)).comp o.par -
    (W.labelMap p.val.2 ψ).comp D
  have hs : Submodule.span ℂ (Set.range b) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact sub_eq_zero.mpr (h n)
  exact sub_eq_zero.mp (show L v = 0 from hs (by rw [hb]; trivial))

end Algebra
open Algebra

/-- Almost every sector satisfies the commutator for all admissible pairs and labels. -/
theorem sectorCommuteNode : SectorCommuteNode := by
  intro V _ _ o T W hb S _ P F dec J D hd
  obtain ⟨b,hb⟩ := hb
  have e (n : ℕ) := sectorIdentities V o T W ⟨b,hb⟩ S P F dec Pairs 3 ![1,-1,-1]
    lengths (labels o J (b n) D) tests tests_cont (by
      intro p ψ
      obtain ⟨τ,ρ,r,a,c,d,pf,sf⟩ := p.property
      exact (words _ _ _ p ψ).mpr (hd τ ρ r _ _ a c d pf sf _ ψ))
  filter_upwards [ae_all_iff.mpr e] with s hs
  intro τ ρ r h f a c d pf sf v ψ
  let p : Pairs := ⟨(h,f),τ,ρ,r,a,c,d,pf,sf⟩
  exact Algebra.extend (dec.wightman s) hb J D p ψ
    (fun n => (words _ _ _ p ψ).mp (hs n p ψ)) v

end
end TargetReconstruction.Flux
