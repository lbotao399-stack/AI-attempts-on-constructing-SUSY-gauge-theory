import LatticeDag.Split.Separate

/-! The common vacuum separates rotational orbits. Start at the last position of a word, using no uniqueness of the vacuum and no additional sector choice. This is the right-hand counterpart of LatticeDag.Split.first_point. -/

noncomputable section

open Filter Topology Set Function
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace Matrix
open MeasureTheory Filter Set Complex GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Action LatticeDag.Symmetry
open LatticeDag.Split
namespace TraceSpin

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

def silent (M : Mixture) : Submodule ℂ Label where
  carrier := {V | ∀ g f, M.T.field (M.T.rot g (M.read V)) f M.T.Ω = 0}
  zero_mem' := by intro g f; simp
  add_mem' := by
    intro V W hv hw g f
    simp only [map_add, LinearMap.add_apply,hv g f,hw g f,add_zero]
  smul_mem' := by
    intro c V hv g f
    simp only [map_smul, LinearMap.smul_apply,hv g f,smul_zero]

theorem silent_rot (B : Built S G o M) (g : SL2 × SL2) {V : Label} (hV : V ∈ silent M) :
    o.rot g V ∈ silent M := by
  intro j f
  rw [← B.rot,← Module.End.mul_apply,← map_mul]
  exact hV _ _

theorem last_point (B : Built S G o M) {k : ℕ} (V : Fin (k + 1) → Label)
    (hV : V (Fin.last k) ∈ silent M) (x : Fin (k + 1) → E4) (hx : ∀ i j, i < j → x i 0 < x j 0) :
    G (k + 1) x V = 0 := by
  rw [← B.value _ V x hx]
  have c0 : Continues M.T (fun j => M.read (V j)) fun _ => 0 := by
    refine ⟨differentiableOn_const _, fun f _ => ?_⟩
    have z : M.T.field (M.read (V (Fin.last k))) (f (Fin.last k)) M.T.Ω = 0 := by
      simpa using hV 1 (f (Fin.last k))
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,Module.End.mul_apply,z]
    simp
  exact continues_unique_euclid (B.continues _ V) c0 hx

theorem highest_point (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) {k : ℕ} (i : Fin k) (V : Fin k → Label) (hV : V i ∈ silent M)
    (hom : ∀ a, Hom o (V a)) (x : Fin k → E4) (hx : Injective fun a => x a 1) (low : ∀ a, a ≠ i → x a 1 < x i 1) : G k x V = 0 := by
  obtain ⟨A, C, hA, hC, R, Ri, hR, R0⟩ := quarter
  rcases k with _ | k
  · exact i.elim0
  have ix : Injective x := fun a b e => hx (by simp only [e])
  rw [← rot.covariant (k + 1) A C hA hC x (fun j => R (x j)) ix (fun j => hR _) V]
  let t : Fin (k + 1) → ℝ := fun a => R (x a) 0
  have ti : Injective t := fun a b e => hx (by simpa [t, R0] using e)
  let σ := Tuple.sort t
  have mono : StrictMono (t ∘ σ) := (Tuple.monotone_sort t).strictMono_of_injective (ti.comp σ.injective)
  have s0 : σ (Fin.last k) = i := by
    by_contra n
    have h1 : t (σ (Fin.last k)) < t i := by simpa [t, R0] using low _ n
    have h2 := mono.monotone (Fin.le_last (σ.symm i))
    simp only [comp_apply, Equiv.apply_symm_apply] at h2
    exact absurd h1 (not_lt.2 h2)
  refine (perm_zero pt σ (fun a => hom_rot _ (hom a)) (Ri.comp ix)).mp ?_
  exact last_point B _ (by rw [comp_apply, s0]; exact silent_rot B (A,C) hV) _ fun a b l => mono l

end TraceSpin

#print axioms TraceSpin.silent_rot
#print axioms TraceSpin.last_point
#print axioms TraceSpin.highest_point
