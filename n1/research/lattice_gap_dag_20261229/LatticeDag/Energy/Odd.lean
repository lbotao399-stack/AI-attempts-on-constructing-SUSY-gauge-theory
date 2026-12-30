import LatticeDag.Energy
import LatticeDag.Parity

/-!
# `OddCurrents` from the conservation of the lattice current

The conservation of `J̄` beside separated words is an estimate of the notes. That the fields are odd is a condition on the list of names.
The rest is separation of points.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi LatticeDag.OneMap LatticeDag.Symmetry

namespace LatticeDag.Energy

variable (P : Programme) (n : Names)

/-- **Leaf. Core.** `J̄` is conserved beside separated words: `ω(J̄_μ(∂_μ h) W) = 0` for `h` away from `W`. Nothing is assumed on the vacuum energy.
In `final_of_small` it is no hypothesis: it follows from the leaf `Ordered.WardBesideHalf` (`Ordered.wardBeside_of_half`, `Ordered.conservedBeside_of_ward`). -/
def ConservedBeside : Prop :=
  ∀ (s : Selection P.R) (α : Fin 2) (h : Test) (w : Word Label), SepA (h :: tests w) →
    Tiny fun i N => ∑ ν, corrA P.R (s.p i) (s.c N) ((n.Jb ν α, partialT ν h) :: w)

variable {n} in
/-- **Condition on the list of names**, like `PlusName`: the labels of the currents are odd polynomials. In the notes they have dimension 7/2. -/
def OddNames (n : Names) : Prop := ∀ μ α, lpar (n.J μ α) = -n.J μ α ∧ lpar (n.Jb μ α) = -n.Jb μ α

variable {P n}

theorem partialT_supp (ν : Fin 4) (h : Test) : tsupport (partialT ν h) ⊆ tsupport h := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hn
  refine hx ?_
  have z : (h : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 0 := not_mem_tsupport_iff_eventuallyEq.1 hn
  simp [partialT, SchwartzMap.pderivCLM_apply, z.fderiv_eq]

theorem sepA_front {h h' : Test} {l : List Test} (s : tsupport h' ⊆ tsupport h) (d : SepA (h :: l)) : SepA (h' :: l) := by
  obtain ⟨c, p⟩ := d
  rw [List.pairwise_cons] at p
  refine ⟨fun f hf => ?_, List.pairwise_cons.2 ⟨fun f hf => disjoint_of_subset_left s (p.1 f hf), p.2⟩⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact (c h (by simp)).of_isClosed_subset (isClosed_tsupport _) s
  · exact c f (by simp [hf])

/-- **`OddCurrents` from the leaf.** The other hypotheses are in the root already. -/
theorem oddCurrents_of_conserved {E : Euclid P} (cons : ConservedBeside P n) (names : OddNames n) (named : Named P n)
    (parity : ParityOfLabels P) (words : SeparatedWords P E) (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) : OddCurrents P := by
  intro s
  refine ⟨fun μ α => ?_, fun α => ?_⟩
  · rw [← (named s).J, ← (named s).Jb, ← parity, ← parity, (names μ α).1, (names μ α).2, map_neg, map_neg]
    exact ⟨rfl, rfl⟩
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  set ω := omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  by_contra ne
  obtain ⟨h, w, hd, nz⟩ := separating cl r _ ne
  obtain ⟨w, rfl⟩ := lift_word (s := s) B.onto w
  have hd' : SepA (h :: tests w) := by
    have : tests ((∑ μ, (P.limit s).T.der μ ((P.limit s).T.Jb μ α), h) :: rd s w) = h :: tests w := by
      change h :: tests (rd s w) = _; rw [tests_rd]
    rwa [this] at hd
  have rules := rules cl r
  have dom : ∀ V : (P.limit s).T.L, SepA (tests ([] ++ (V, h) :: rd s w)) := fun V => by
    change SepA (h :: tests (rd s w)); rwa [tests_rd]
  have zero : ω ((0, h) :: rd s w) = 0 := by
    have := rules.label [] (rd s w) 0 0 1 h (dom 0)
    simpa using this
  have sum : ∀ t : Finset (Fin 4), ω ((∑ μ ∈ t, (P.limit s).T.der μ ((P.limit s).T.Jb μ α), h) :: rd s w) =
      -∑ μ ∈ t, ω (rd s ((n.Jb μ α, partialT μ h) :: w)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | insert a t ha ih =>
      have e := rules.label [] (rd s w) ((P.limit s).T.der a ((P.limit s).T.Jb a α)) (∑ μ ∈ t, (P.limit s).T.der μ ((P.limit s).T.Jb μ α)) 1 h (dom _)
      have d := rules.der [] (rd s w) ((P.limit s).T.Jb a α) a h (dom _)
      simp only [List.nil_append, one_smul, one_mul] at e d
      rw [Finset.sum_insert ha, Finset.sum_insert ha, e, ih, d, ← (named s).Jb, neg_add]
      rfl
  refine nz ?_
  rw [sum, neg_eq_zero]
  have lim : Tiny fun i N => ∑ μ, (corrA P.R (s.p i) (s.c N) ((n.Jb μ α, partialT μ h) :: w) - ω (rd s ((n.Jb μ α, partialT μ h) :: w))) := by
    have : ∀ t : Finset (Fin 4), Tiny fun i N => ∑ μ ∈ t,
        (corrA P.R (s.p i) (s.c N) ((n.Jb μ α, partialT μ h) :: w) - ω (rd s ((n.Jb μ α, partialT μ h) :: w))) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro ε hε; simp [hε]
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tiny_words words s B (w := (n.Jb a α, partialT a h) :: w) (sepA_front (partialT_supp a h) hd')).add ih
    exact this _
  simp only [Finset.sum_sub_distrib] at lim
  exact eq_of_tiny (iterLim_const _) (iterLim_const _)
    (((cons s α h w hd').add lim.neg).congr fun i N => by ring : Tiny fun _ _ => (∑ μ, ω (rd s ((n.Jb μ α, partialT μ h) :: w))) - 0)

end LatticeDag.Energy
