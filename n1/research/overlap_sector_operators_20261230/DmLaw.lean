import DmState
import DmEnd
import LoEnd
import QlBundle
import SzEnd

/-!
# All dominated states inherit the same vacuum identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ} {B C : T.H →L[ℂ] T.H}


theorem vector_unique (s : Seed T) {u v : T.U.smooth} (h : Vector T F u)
    (k : Vector T F v) : u = v := by
  apply Subtype.ext
  apply separate s
  intro A
  simpa only [inner_conj_symm] using congrArg conj ((h A).symm.trans (k A))

theorem ward (d : ChargeLift.Data T) {u : T.U.smooth} (h : Vector T F u)
    (e : Fixed T u) : Ward T F := by
  intro a P
  obtain ⟨D,p,f⟩ := ChargeLift.varied (ChargeLift.direct d a) P.2
  obtain ⟨Y,q,g⟩ := ChargeLift.varied (ChargeLift.dotted d a) P.2
  refine ⟨⟨⟨D,p⟩,f⟩,⟨⟨Y,q⟩,g⟩,?_⟩
  intro A j
  obtain ⟨r,t⟩ := ChargeLift.kills d u e a
  rw [h]
  rcases j with j|j
  · rw [← j,ChargeLift.star_other d,t,Submodule.coe_zero,inner_zero_left,neg_zero]
  · rw [← j,d.star,r,Submodule.coe_zero,inner_zero_left,neg_zero]

theorem insert (s : Seed T) (a : Graded T) (u : T.U.smooth)
    {E : T.H → T.U.smooth} (e : Projection T E) : Insertion T u E := by
  rw [proj_unique e]
  intro A p P q ι G X t
  obtain ⟨Z,⟨k,l⟩,_⟩ := SectorLimit.spacelike s a _ (canonical T) A p
  rw [← SectorLimit.lift_action s (canonical T) k q]
  exact l t (P T.Ω) u

theorem law : StateLaw := by
  intro T s a E e F c hc h
  obtain ⟨B,⟨p,k,m⟩,_⟩ := (representation s F c hc).mp h
  obtain ⟨u,r,f⟩ := action s p
  have j : B (T.Ω : T.H) = u := f 1 (unit_poly T)
  have v : Vector T F u := by
    intro A
    rw [m,← ContinuousLinearMap.adjoint_inner_left,k.1,j]
  refine ⟨u,⟨v,r,?_,insert s a u e,?_,?_⟩,fun y l => vector_unique s l.1 v⟩
  · rw [← j]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right k.2.1 (norm_nonneg _))
  · intro ι W w
    exact LorentzCorner.invariance e w u r
  · intro d
    exact ⟨ward d v r,ChargeLift.kills d u r⟩

#print axioms DominatedState.vector_unique
#print axioms DominatedState.ward
#print axioms DominatedState.insert
#print axioms DominatedState.law
end DominatedState
