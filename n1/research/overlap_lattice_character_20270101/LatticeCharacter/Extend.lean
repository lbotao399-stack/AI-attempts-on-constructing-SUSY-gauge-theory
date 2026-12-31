import LatticeCharacter.Exceptional

/-! Extend the comparison from independently projected generators. Only slotwise linearity of the centred field is required. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme} {G : Set Label} {k : ℕ}

theorem apply_update (V : Fin k → Label) (a : Fin k) (x : Label) :
    (fun j => lQuarter (update V a x j)) =
    update (fun j => lQuarter (V j)) a (lQuarter x) := by
  funext j
  by_cases e : j = a
  · subst j
    simp
  · simp [update_of_ne e]

theorem extend_difference (cov : OneMap.Covariant P.R) (span : Submodule.span ℂ G = ⊤)
    (h : ChargeTwo P G (corrA P.R)) (s : Selection P.R) (f : Fin k → Test)
    (hf : Sp f) (V : Fin k → Label) : Difference P s f V := by
  refine multi_ind (Difference P s f) _ (seeds_span span)
    (fun _ => difference_seeds cov h s hf) (fun v a => ?_)
    (fun v a x y hx hy => ?_) (fun v a c x hx => ?_) V
  · refine Split.Tiny.zero.congr fun i N => ?_
    rw [apply_update,map_zero]
    have e : ∀ u : Fin k → Label, P.R.corr (s.p i) (s.c N) (update u a 0) f = 0 := by
      intro u
      simpa only [zero_smul,zero_mul] using corr_smul_left P.R (s.p i) (s.c N) u f a 0 0
    rw [e,e,sub_zero]
  · unfold Difference at *
    refine (hx.add hy).congr fun i N => ?_
    simp only [apply_update,map_add,corr_add_left]
    ring
  · unfold Difference at *
    refine (Split.Tiny.smul hx c).congr fun i N => ?_
    simp only [apply_update,map_smul,corr_smul_left]
    ring

end LatticeCharacter

#print axioms LatticeCharacter.apply_update
#print axioms LatticeCharacter.extend_difference
