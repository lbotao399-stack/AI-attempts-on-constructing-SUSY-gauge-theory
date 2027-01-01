import TargetStressDecay.Insertion
import GoT.Lib.Energy
import GoT.Lib.Deriv
import GoT.Proof.SymbolBound
import Recon.Stmt.Points

/-! Use the reconstruction's actual low-energy subspace, with its closed upper endpoint. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

omit [CompleteSpace H] in
theorem closed (E : ℝ) : IsClosed (U.low E : Set H) := by
  change IsClosed {v : H | ∀ f : GoT.Test, Disjoint (tsupport (symbol f)) {p | p 0 ≤ E} →
    smear U f v = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (smear U f).continuous continuous_const

theorem complete (E : ℝ) : CompleteSpace (U.low E) :=
  (closed U E).completeSpace_coe

attribute [local instance] complete

def band (E : ℝ) : H →L[ℂ] H := (U.low E).starProjection

theorem mem (E : ℝ) (x : H) : band U E x ∈ U.low E :=
  Submodule.starProjection_apply_mem _ _

theorem fix {E : ℝ} {x : H} (h : x ∈ U.low E) : band U E x = x :=
  Submodule.starProjection_eq_self_iff.mpr h

omit [CompleteSpace H] in
theorem nest {x y : ℝ} (h : x ≤ y) : U.low x ≤ U.low y := by
  intro w hw
  exact (mem_low U).mpr fun f hf =>
    (mem_low U).mp hw f (hf.mono_right (fun _ q => le_trans q h))

theorem windows : Cuts (band U) := by
  constructor
  · intro E _
    exact Submodule.starProjection_norm_le _
  · intro x y _ h
    exact Submodule.starProjection_comp_starProjection_of_le (nest U h)
  · intro x y _ h
    ext v
    exact fix _ (nest U h (mem _ _ v))

theorem stable (f : GoT.Test) {E : ℝ} {v : H} (h : v ∈ U.low E) :
    smear U f v ∈ U.low E := by
  apply (mem_low U).mpr
  intro g hg
  rw [← smear_conv,conv_comm,smear_conv,(mem_low U).mp h g hg,map_zero]

end
end TargetStressDecay

#print axioms TargetStressDecay.closed
#print axioms TargetStressDecay.complete
#print axioms TargetStressDecay.band
#print axioms TargetStressDecay.mem
#print axioms TargetStressDecay.fix
#print axioms TargetStressDecay.nest
#print axioms TargetStressDecay.windows
#print axioms TargetStressDecay.stable
