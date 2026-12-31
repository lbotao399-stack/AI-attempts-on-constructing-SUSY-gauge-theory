import GapAverage.Port.SectorExpansion
import LatticeDag.SectorNodes
import GapAverage.Port.SectorRoot.Dense

/-! # Words under translations

A translation moves all test functions of a word (`vec_shift`), in the same way in all sectors. The vectors of words are dense in the Hilbert space
(`dense_vec`); this uses `cyclic` for the plain norm only. -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open MeasureTheory GoT GoT.Theory GoT.PoincareRep LatticeGap LatticeDag.Sectors

namespace SectorRoot

section shift

variable {T : Theory}

/-- All test functions of a word moved by `y`. -/
def shift (y : E4) : Combo T →ₗ[ℂ] Combo T := Finsupp.lmapDomain ℂ ℂ (List.map fun p => (p.1, Deriv.tr y p.2))

theorem tr_cpt {f : Test} (hf : HasCompactSupport f) (y : E4) : HasCompactSupport (Deriv.tr y f) := by
  have := hf.comp_homeomorph (Homeomorph.subRight y)
  have e : (Deriv.tr y f : E4 → ℂ) = f ∘ Homeomorph.subRight y := by ext x; simp
  rwa [e]

theorem cpt_induction {p : Combo T → Prop} (single : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) → p (Finsupp.single l 1)) (zero : p 0)
    (add : ∀ X Y, p X → p Y → p (X + Y)) (smul : ∀ (c : ℂ) X, p X → p (c • X)) {X : Combo T} (hX : X ∈ cpt T) : p X := by
  rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _] at hX
  induction hX using Submodule.span_induction with
  | mem X hX => obtain ⟨l, hl, rfl⟩ := hX; exact single l hl
  | zero => exact zero
  | add X Y _ _ a b => exact add X Y a b
  | smul c X _ a => exact smul c X a

theorem shift_mem {X : Combo T} (hX : X ∈ cpt T) (y : E4) : shift y X ∈ cpt T := by
  refine cpt_induction (p := fun X => shift y X ∈ cpt T) (fun l hl => ?_) (by beta_reduce; rw [map_zero]; exact zero_mem _)
    (fun X Y a b => by beta_reduce; rw [map_add]; exact add_mem a b) (fun c X a => by beta_reduce; rw [map_smul]; exact Submodule.smul_mem _ c a) hX
  beta_reduce
  rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine Finsupp.single_mem_supported ℂ _ fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact tr_cpt (hl p hp) y

theorem word_shift (F : Sector T) (hF : Fields F.theory) (y : E4) (l : List (T.L × Test)) :
    (word F (l.map fun p => (p.1, Deriv.tr y p.2)) : F.H) = F.U.trans y (word F l : F.H) := by
  induction l with
  | nil => exact (hF.vacuum_trans y).symm
  | cons p l ih =>
    have e1 : word F (p :: l) = F.field p.1 p.2 (word F l) := by simp [LatticeDag.Sectors.word]
    have e2 : word F ((p :: l).map fun p => (p.1, Deriv.tr y p.2)) = F.field p.1 (Deriv.tr y p.2) (word F (l.map fun p => (p.1, Deriv.tr y p.2))) := by simp [LatticeDag.Sectors.word]
    rw [e1, e2, hF.field_trans p.1 y p.2 (Deriv.tr y p.2) (fun x => by simp) (word F l)]
    exact congrArg (fun v : F.U.smooth => (F.field p.1 (Deriv.tr y p.2) v : F.H)) (Subtype.ext ih)

theorem vec_shift (F : Sector T) (hF : Fields F.theory) (y : E4) {X : Combo T} (hX : X ∈ cpt T) :
    (vec F (shift y X) : F.H) = F.U.trans y (vec F X : F.H) := by
  refine cpt_induction (p := fun X => (vec F (shift y X) : F.H) = F.U.trans y (vec F X : F.H)) (fun l _ => ?_) (by simp)
    (fun X Y a b => by beta_reduce; rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, a, b, map_add])
    (fun c X a => by beta_reduce; rw [map_smul, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, a, map_smul]) hX
  beta_reduce
  rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, one_smul, one_smul]
  exact word_shift F hF y l

/-- The vectors of words are dense. -/
theorem dense_vec (hT : Fields T) : Dense {v : T.H | ∃ X ∈ cpt T, v = (vec (whole T) X : T.H)} := by
  have loc : ∀ w ∈ T.localVectors, ∃ X ∈ cpt T, w = vec (whole T) X := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, hl, rfl⟩ := hw
      exact ⟨Finsupp.single l 1, Finsupp.single_mem_supported ℂ _ hl, by rw [vec_single, one_smul]; rfl⟩
    | zero => exact ⟨0, zero_mem _, (map_zero _).symm⟩
    | add v w _ _ a b =>
      obtain ⟨X, hX, a⟩ := a
      obtain ⟨Y, hY, b⟩ := b
      exact ⟨X + Y, add_mem hX hY, by rw [map_add, a, b]⟩
    | smul c v _ a =>
      obtain ⟨X, hX, a⟩ := a
      exact ⟨c • X, Submodule.smul_mem _ c hX, by rw [map_smul, a]⟩
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu, h1⟩ := Metric.mem_closure_iff.mp (dense_smooth T.U v) (ε / 2) (half_pos hε)
  obtain ⟨w, hw, h2⟩ := hT.cyclic ⟨u, hu⟩ 0 (ε / 2) (half_pos hε)
  rw [Point.energy_zero] at h2
  obtain ⟨X, hX, e⟩ := loc w hw
  refine ⟨w, ⟨X, hX, by rw [e]⟩, ?_⟩
  have h2' : dist u (w : T.H) < ε / 2 := by rw [dist_eq_norm]; exact h2
  linarith [dist_triangle v u w]

end shift

end SectorRoot
