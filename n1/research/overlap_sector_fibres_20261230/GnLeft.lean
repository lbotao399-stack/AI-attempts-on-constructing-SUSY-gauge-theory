import GnClaim
import DmPoly

/-!
# Left multiplication and descent along a quotient onto a linear range
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

variable {H : Type} [AddCommGroup H] [Module ℂ H]

def multiply (T : Theory) : localPoly T →ₗ[ℂ] Module.End ℂ (localPoly T) where
  toFun A := {
    toFun := times A
    map_add' B C := Subtype.ext (mul_add A.val B.val C.val)
    map_smul' c B := Subtype.ext (mul_smul_comm c A.val B.val) }
  map_add' A B := LinearMap.ext fun C => Subtype.ext (add_mul A.val B.val C.val)
  map_smul' c A := LinearMap.ext fun B => Subtype.ext (smul_mul_assoc c A.val B.val)

def action (q : localPoly T →ₗ[ℂ] H) (u : LinearMap.range q →ₗ[ℂ] localPoly T) :
    localPoly T →ₗ[ℂ] Module.End ℂ (LinearMap.range q) where
  toFun A := q.rangeRestrict.comp ((multiply T A).comp u)
  map_add' A B := by
    apply LinearMap.ext
    intro x
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' c A := by
    apply LinearMap.ext
    intro x
    simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem splitting {V : Type} [AddCommGroup V] [Module ℂ V]
    (q : V →ₗ[ℂ] H) (p : LinearMap.range q = ⊤) :
    ∃ u : H →ₗ[ℂ] V, q.comp u = LinearMap.id :=
  q.exists_rightInverse_of_surjective p

theorem respect {V : Type} [AddCommGroup V] [Module ℂ V]
    (q r : V →ₗ[ℂ] H) (h : ∀ B, q B = 0 → r B = 0) {x y : V} (e : q x = q y) :
    r x = r y := by
  have w := h (x-y) ((map_sub q x y).trans (sub_eq_zero.mpr e))
  exact sub_eq_zero.mp ((map_sub r x y).symm.trans w)

theorem descend (q : localPoly T →ₗ[ℂ] H)
    (h : ∀ A B, q B = 0 → q (times A B) = 0) :
    ∃ π : localPoly T →ₗ[ℂ] Module.End ℂ (LinearMap.range q),
      ∀ A B, π A (q.rangeRestrict B) = q.rangeRestrict (times A B) := by
  obtain ⟨u,e⟩ := splitting (H := ↥(LinearMap.range q)) (V := ↥(localPoly T)) q.rangeRestrict
    (LinearMap.range_rangeRestrict q)
  refine ⟨action q u,?_⟩
  intro A B
  have v : q (u (q.rangeRestrict B)) = q B :=
    congrArg Subtype.val (LinearMap.congr_fun e (q.rangeRestrict B))
  let M : localPoly T →ₗ[ℂ] H := q.comp (multiply T A)
  have z : M (u (q.rangeRestrict B)) = M B :=
    SectorGNS.respect (V := ↥(localPoly T)) (H := H) (x := u (q.rangeRestrict B)) (y := B)
      q M (h A) v
  exact Subtype.ext z

#print axioms SectorGNS.multiply
#print axioms SectorGNS.action
#print axioms SectorGNS.splitting
#print axioms SectorGNS.respect
#print axioms SectorGNS.descend
end SectorGNS
