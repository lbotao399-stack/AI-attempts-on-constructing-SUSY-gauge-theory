import SectorGap.JetPair

/-!
# Orthogonality to classically null grouped words

There is a unique nearest grouped representative at each weight.
Existence follows from the algebraic dual of the finite null space.
This uses the norm of word coefficients, never a physical norm.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

def nulls (k : ℕ) : Submodule ℂ Raw := slice k ⊓ classicalZero

theorem nulls_finite (k : ℕ) : FiniteDimensional ℂ (nulls k) := by
  haveI := slice_finite k
  exact Submodule.finiteDimensional_of_le (inf_le_left : nulls k ≤ slice k)

def test (k : ℕ) : nulls k →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (nulls k) where
  toFun P := (pairing P.val).domRestrict (nulls k)
  map_add' P Q := by ext x; simp [LinearMap.domRestrict_apply]
  map_smul' c P := by ext x; simp [LinearMap.domRestrict_apply]

theorem onto (k : ℕ) : Function.Surjective (test k) := by
  haveI := nulls_finite k
  apply LinearMap.range_eq_top.mp
  have h : (LinearMap.range (test k)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro P u
    have e := (Submodule.mem_dualCoannihilator P).mp u (test k P) ⟨P,rfl⟩
    exact Subtype.ext (definite P.property.1 e)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (test k)),
    h,Submodule.dualAnnihilator_bot]

theorem solve (k : ℕ) (X : Raw) :
    ∃ Y ∈ nulls k, ∀ Z ∈ nulls k, pairing (X-Y) Z = 0 := by
  obtain ⟨Y,e⟩ := onto k ((pairing X).domRestrict (nulls k))
  refine ⟨Y.val,Y.property,fun Z h => ?_⟩
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (LinearMap.congr_fun e ⟨Z,h⟩).symm

structure Nearest (k : ℕ) (P Q : Raw) : Prop where
  inside : Q ∈ slice k
  same : P - Q ∈ classicalZero
  perp : ∀ Z ∈ nulls k, pairing (P-Q) Z = 0

theorem nearest_self {k : ℕ} {P : Raw} (h : P ∈ slice k) : Nearest k P P :=
  ⟨h,by rw [sub_self]; exact zero_mem _,fun Z _ => by rw [sub_self,map_zero]; rfl⟩

theorem Nearest.unique {k : ℕ} {P Q R : Raw} (h : Nearest k P Q) (d : Nearest k P R) :
    Q = R := by
  have e : Q-R = (P-R) - (P-Q) := by abel
  have s := sub_mem h.inside d.inside
  have n : Q-R ∈ nulls k := ⟨s,e.symm ▸ sub_mem d.same h.same⟩
  apply sub_eq_zero.mp
  apply definite s
  have b := congrArg pairing e
  rw [b,map_sub pairing,LinearMap.sub_apply,d.perp _ n,h.perp _ n,sub_self]

theorem nearest_word (l : List Factor) : ∃ Q, Nearest (wordWeight l) (word l) Q := by
  obtain ⟨Y,t,h⟩ := solve (wordWeight l) (word l - normalize (word l))
  refine ⟨normalize (word l) + Y,add_mem (grade_slice _ (normalize_word _)) t.1,?_,?_⟩
  · rw [← sub_sub]
    exact sub_mem ((Submodule.Quotient.eq classicalZero).mp (normalize_class _).symm) t.2
  rw [← sub_sub]
  exact h

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.onto
#print axioms SectorGap.LocalOrder.Jets.solve
#print axioms SectorGap.LocalOrder.Jets.Nearest.unique
#print axioms SectorGap.LocalOrder.Jets.nearest_word
