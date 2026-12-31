import SectorGap.BlockPieces

/-!
# A finite list containing every permitted input coefficient

The list depends only on the weight bound. The same list works for
every spacing, every period and every coefficient of every test jet.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

theorem finite_letters (k : ℕ) : {p : Letter | p.weight ≤ k}.Finite := by
  have h := List.finite_length_le (Fin 4) k
  have u := Set.finite_univ (α := Fin 4)
  have a := (h.prod (u.prod u)).image fun v => Letter.curv v.1 v.2.1 v.2.2
  have b := (h.prod u).image fun v => Letter.gluino v.1 v.2
  refine (a.union b).subset ?_
  rintro (⟨ds,μ,ν⟩|⟨ds,α⟩) e <;> simp only [Set.mem_setOf_eq,Letter.weight] at e
  · exact Or.inl ⟨(ds,μ,ν),⟨show ds.length ≤ k by omega,trivial,trivial⟩,rfl⟩
  · exact Or.inr ⟨(ds,α),⟨show ds.length ≤ k by omega,trivial⟩,rfl⟩

theorem finite_factors (k : ℕ) : {p : Factor | p.1.weight ≤ k}.Finite := by
  exact ((finite_letters k).prod (Set.finite_univ (α := Fin 3))).subset fun _ h => ⟨h,trivial⟩

theorem letter_bound {p : Factor} {l : List Factor} (h : p ∈ l) :
    p.1.weight ≤ wordWeight l :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

theorem finite_lists (k : ℕ) : {l : List Factor | wordWeight l ≤ k}.Finite := by
  have : Finite {p : Factor // p.1.weight ≤ k} := finite_factors k
  refine ((List.finite_length_le {p : Factor // p.1.weight ≤ k} k).image
    (List.map Subtype.val)).subset fun l h => ?_
  change wordWeight l ≤ k at h
  have a : ∀ p ∈ l, p.1.weight ≤ k := fun p e => (letter_bound e).trans h
  have b : l.length ≤ wordWeight l := by
    clear h a
    induction l with
    | nil => simp
    | cons p l ih =>
      have v := minimum p
      simp only [wordWeight,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  lift l to List {p : Factor // p.1.weight ≤ k} using a
  exact ⟨l,by simpa using b.trans h,rfl⟩

def roster (k : ℕ) := (finite_lists k).toFinset

theorem in_roster (k : ℕ) (l : List Factor) : l ∈ roster k ↔ wordWeight l ≤ k :=
  Set.Finite.mem_toFinset _

theorem expand_raw {k : ℕ} {P : Raw} (h : P ∈ rawDim k) :
    P = ∑ l ∈ roster k, coeffL l P • word l := by
  classical
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,_,d,rfl⟩ := e
    have q (u : List Factor) : coeffL u (word l) = if l = u then 1 else 0 :=
      coeff_word u l
    simp only [q,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,if_pos ((in_roster k l).mpr d)]
  | zero => simp
  | add A B _ _ ha hb =>
    simp only [map_add,add_smul,Finset.sum_add_distrib,← ha,← hb]
  | smul c A _ ha =>
    simp only [map_smul,smul_assoc,← Finset.smul_sum,← ha]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.finite_lists
#print axioms SectorGap.LocalOrder.Wick.expand_raw
