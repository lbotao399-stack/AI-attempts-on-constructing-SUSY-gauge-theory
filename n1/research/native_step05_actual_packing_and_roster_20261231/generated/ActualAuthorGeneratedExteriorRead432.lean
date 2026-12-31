import Paper.Target
import OriginalActualExteriorCoefficientRead851
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! Literal author Grassmann fields and the existing original generated
canonical open-word coefficient reader share one exact finite exterior
coordinate map. This is coefficient-interface registration, not a
producer of the generated RG history or marked quantitative recurrence. -/
noncomputable section
namespace Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators
open XuGap.ActualWickOrderedRecords851 XuGap.ActualCanonicalOpenWord851
  XuGap.ActualExteriorCoefficientRead851

abbrev Slot (N : ℕ+) := Fin (Fintype.card (Paper.Component N))

/-- Exactly the slot order of Paper.berezin, not a separately selected
spin/color/gauge order. -/
def slotEquiv (N : ℕ+) : Paper.Component N ≃ Slot N := Fintype.equivFin _

def toSlots (N : ℕ+) : (Paper.Component N → ℂ) →ₗ[ℂ] (Slot N →₀ ℂ) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).symm.toLinearMap.comp
    { toFun := fun v i => v ((slotEquiv N).symm i)
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }

def fromSlots (N : ℕ+) : (Slot N →₀ ℂ) →ₗ[ℂ] (Paper.Component N → ℂ) where
  toFun v p := v (slotEquiv N p)
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem toSlots_single (N : ℕ+) (p : Paper.Component N) :
    toSlots N (Pi.single p 1) = signedBasis (Slot N) (slotEquiv N p) := by
  classical
  have h : (fun i : Slot N => Pi.single p (1:ℂ) ((slotEquiv N).symm i)) =
      Pi.single (slotEquiv N p) 1 := by
    funext i
    by_cases hi : i=slotEquiv N p
    · subst i
      simp
    · have hn : (slotEquiv N).symm i ≠ p := by
        intro he
        apply hi
        rw [←he,Equiv.apply_symm_apply]
      simp [Pi.single_apply,hi,Ne.symm hi,hn,Ne.symm hn]
  change (Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).symm
    (fun i => Pi.single p 1 ((slotEquiv N).symm i)) = _
  rw [h,Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

theorem fromSlots_toSlots (N : ℕ+) :
    (fromSlots N).comp (toSlots N) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext p
  change (Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).symm
    (fun i => v ((slotEquiv N).symm i)) (slotEquiv N p) = v p
  have h := congrFun ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Slot N)).apply_symm_apply
    (fun i => v ((slotEquiv N).symm i))) (slotEquiv N p)
  exact h.trans (by simp)

abbrev OutExt (N : ℕ+) := ExteriorAlgebra ℂ (Slot N →₀ ℂ)

def authorMap (N : ℕ+) : Paper.Grassmann N →ₐ[ℂ] OutExt N :=
  ExteriorAlgebra.map (toSlots N)

theorem authorMap_injective (N : ℕ+) : Function.Injective (authorMap N) := by
  have h : (ExteriorAlgebra.map (fromSlots N)).comp (authorMap N) =
      AlgHom.id ℂ (Paper.Grassmann N) := by
    unfold authorMap
    rw [ExteriorAlgebra.map_comp_map,fromSlots_toSlots,ExteriorAlgebra.map_id]
  intro x y hxy
  have hh := congrArg (ExteriorAlgebra.map (fromSlots N)) hxy
  have hx := DFunLike.congr_fun h x
  have hy := DFunLike.congr_fun h y
  exact hx.symm.trans (hh.trans hy)

theorem authorMap_gluino (N : ℕ+) (p : Paper.Component N) :
    authorMap N (Paper.gluino p) =
      ExteriorAlgebra.ι ℂ (signedBasis (Slot N) (slotEquiv N p)) := by
  rw [Paper.gluino,authorMap,ExteriorAlgebra.map_apply_ι,toSlots_single]

theorem authorMap_word (N : ℕ+) (w : List (Paper.Component N)) :
    authorMap N ((w.map Paper.gluino).prod) =
      openProduct (signedBasis (Slot N)) (w.map (slotEquiv N)) := by
  induction w with
  | nil => simp [openProduct]
  | cons p w ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,authorMap_gluino,openProduct,ih]

/-- The actual generated canonical read on the literal ordered author
word, including repetition collision and exact sorting sign. -/
theorem author_word_coefficient (N : ℕ+) (w : List (Paper.Component N))
    (S : Finset (Slot N)) :
    actualOutputCoefficient S (authorMap N ((w.map Paper.gluino).prod)) =
      match actualCanonicalOpen (w.map (slotEquiv N)) with
      | none => 0
      | some (z,v) => if v.toFinset=S then z else 0 := by
  rw [authorMap_word,actualCanonicalCoefficient]

/-- Exact author one-face strength mark coefficient source. -/
theorem authorMap_strength (N : ℕ+) (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (ρ σ α : Fin 4) :
    authorMap N (Paper.latticeField x U (.strength ρ σ α)) =
      ∑ a : Fin 3, Paper.fieldStrength U x ρ σ a •
        openProduct (signedBasis (Slot N)) [slotEquiv N (x,α,a)] := by
  simp [Paper.latticeField,openProduct,authorMap_gluino]

/-- Exact author centered pair polynomial at the canonical generated
coefficient interface. The physical −6 scalar is preserved once. -/
theorem authorMap_bilinear (N : ℕ+) (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (u : Bool) :
    authorMap N (Paper.latticeField x U (.bilinear u)) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin 3,
        (Paper.chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) •
          Paper.gammaFive))) α β •
        openProduct (signedBasis (Slot N)) [slotEquiv N (x,α,a),slotEquiv N (x,β,a)])
       -6 • 1 := by
  simp [Paper.latticeField,openProduct,map_sub,authorMap_gluino]

/-- Complete coefficient equality, not merely equality of the empty
coefficient or a fixed physical bra. -/
theorem author_complete_coefficient_ext (N : ℕ+) (v w : Paper.Grassmann N)
    (h : ∀ S : Finset (Slot N),
      actualOutputCoefficient S (authorMap N v)=
        actualOutputCoefficient S (authorMap N w)) : v=w := by
  apply authorMap_injective N
  apply (actualOutputBasis (O:=Slot N)).repr.injective
  ext S
  exact h S

#print axioms author_word_coefficient
#print axioms authorMap_strength
#print axioms authorMap_bilinear
#print axioms author_complete_coefficient_ext
end Paper.ActualAuthorGeneratedExteriorRead432
