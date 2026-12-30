import GaLift
import GaSecond
import GaCharges
import GaExpectation
import GaNorm
import GaUnitary
import GaDistant
import GaSelectionRule

/-!
# The charge-four symmetry from the old functional to the invariant value
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem construct : Target := by
  intro T M ι V k γ s g c h u b
  obtain ⟨a,d,l,r,t⟩ := charges c
  have j := (from_words s a l).mp u
  obtain ⟨G,m,_⟩ := (unitary h d).mp j
  have p := canonical T
  obtain ⟨z,q,_⟩ := SectorValue.values_unique (T := T) s.field_trans (SectorValue.on_fixed b) _ p
  obtain ⟨v,f,x,w,_⟩ := action s h d G m
  have n := normalize s g a h d G m
  obtain ⟨e,y,o,_⟩ := odd_moments s h r t G m _ p z q
  obtain ⟨i,b'⟩ := second s g h r t G m _ p z q
  refine ⟨G,_,z,m,p,q,v,f,x,w _ p,fun B => ?_,covariance s h G m _ p z q,e,y,o,?_⟩
  · obtain ⟨t',_,c',_,j'⟩ := n B
    exact ⟨t',c' _ p,j'⟩
  · intro nonzero
    obtain ⟨t',d',l',_,r'⟩ := b' nonzero
    exact ⟨t',i.mp nonzero,d',l',r'⟩

#print axioms SectorSymmetry.construct
end SectorSymmetry
