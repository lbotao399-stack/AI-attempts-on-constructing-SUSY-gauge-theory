import MassLift.Readings

/-! The normalized source has a witness before any vacuum-energy conclusion. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}

theorem separated_cons {f : Test} {w : Word} (h : SepA (f :: tests w)) :
    OneMap.Separated (Fin.cons f fun j : Fin w.length => (w.get j).2 :
      Fin (w.length + 1) → Test) := by
  let u := (Fin.cons f fun j : Fin w.length => (w.get j).2 : Fin (w.length + 1) → Test)
  have e : List.ofFn u = f :: tests w := by
    rw [List.ofFn_succ]
    congr 1
    conv_rhs => rw [tests, ← List.ofFn_get w, List.map_ofFn]
    rfl
  have a := apart_ofFn (f := u) (by rwa [e])
  refine ⟨a.1, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with l|l
  · exact a.2 i j l
  · exact (a.2 j i l).symm

theorem witness (h : CarriesPlus X) :
    ∃ V : Label, ∀ s : Selection P.R, PlusInA X s V := by
  obtain ⟨𝓕, mem, _, _, V, _, d⟩ := h
  refine ⟨V,fun s f w sep => ?_⟩
  have n : plusFam X.Z - fam P.R V ∈ OneMap.null P.tr 𝓕 := by
    simpa using neg_mem d
  let F := fun j : Fin w.length => fam P.R (w.get j).1
  let g := (Fin.cons f fun j : Fin w.length => (w.get j).2 : Fin (w.length + 1) → Test)
  have a := n.2 _ (Fin.cons (plusFam X.Z - fam P.R V) F) g 0
    (fun j => Fin.cases n.1 (fun j => by simpa [F] using mem (w.get j).1) j)
    (separated_cons sep) rfl
  have e (i N : ℕ) : OneMap.corr P.tr i N (Fin.cons (plusFam X.Z - fam P.R V) F) g =
      insertA X f w i N - corrA P.R i N ((V,f) :: w) := by
    have b := OneMap.corr_add (tr := P.tr) i N (Fin.cons 0 F) g 0
      (plusFam X.Z - fam P.R V) (fam P.R V)
    simp only [Fin.update_cons_zero, sub_add_cancel] at b
    rw [eq_sub_iff_add_eq]
    have c := OneMap.corr_cons P.R i N (plusFam X.Z) f w
    rw [OneMap.field_plusFam X] at c
    have e₁ : OneMap.corr P.tr i N (Fin.cons (plusFam X.Z) F) g = insertA X f w i N := c
    have e₂ : OneMap.corr P.tr i N (Fin.cons (fam P.R V) F) g =
        corrA P.R i N ((V,f) :: w) := OneMap.corr_cons P.R i N (fam P.R V) f w
    rw [← e₁,b,e₂]
  simp only [e] at a
  exact a.sub s.hp s.hc

#print axioms MassLift.separated_cons
#print axioms MassLift.witness

end MassLift
end
