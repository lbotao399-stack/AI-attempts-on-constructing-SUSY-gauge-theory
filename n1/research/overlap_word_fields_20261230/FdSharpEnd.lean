import FdSharpOrderClaim
import FdSharpRead
import FdSharpTime
import EbEnd
import FdEnergyEnd
import GoT.Proof.BorelCalculus
import GoT.Proof.SymbolBound
import GoT.Proof.VectorMeasure

/-!
# From the sharp-time distribution to a unique smooth field with the full energy bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem sharp_orders : SharpOrderClaim := by
  intro T A s q b
  obtain ⟨S,⟨e,_,_,t,h,k⟩,-⟩ := real_time_smear A q b
  have z : ∀ V N m, Bilateral T A V N m → ∀ i, GraphOrder T S V (N+m) i :=
    fun V N m j => InsertionEstimate.order s t V N m (smear_bilateral q e j)
  have g : ∀ V, ∃ n, ∀ i, GraphOrder T S V n i := by
    intro V
    obtain ⟨N,m,j⟩ := b V
    exact ⟨N+m,z V N m j⟩
  obtain ⟨B⟩ := Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U s
  obtain ⟨F,⟨r,j,u⟩,-⟩ := all_orders_field B S t g
  refine ⟨S,⟨e,z,F,⟨r,j,represented_bound (zero_graph g) r,u,fun a => operator_star r (h a),
    fun p => operator_move r (k p)⟩,?_⟩,fun G i => smear_unique i.1 e⟩
  exact fun G i => represents_unique i.1 r

theorem sharp_field : SharpFieldClaim := by
  intro T A s q b a m
  obtain ⟨S,⟨e,_,⟨F,⟨r,_,f,u,h,k⟩,-⟩⟩,-⟩ := sharp_orders A s q b
  have z := h a
  have y := k m
  refine ⟨F,⟨?_,f,z,y,generator f z y,u,?_⟩,?_⟩
  · intro V p v w
    exact ⟨(e V p v w).1,(r V p v w).symm.trans (e V p v w).2⟩
  · intro W tot core
    exact regular (T := withField T F) W tot core f (fun V p g _ j v _ w _ => z V p g j v w)
  · intro G i
    apply represents_unique _ r
    intro V p v w
    exact (e V p v w).2.trans (i.1 V p v w).2.symm

#print axioms FieldReconstruction.sharp_orders
#print axioms FieldReconstruction.sharp_field
end FieldReconstruction
