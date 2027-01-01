import ChargeLimit.TreeHaarBranch

/-! Four prescribed crossings and fifteen gauged links leave 45 independent fine coordinates per coarse site. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

def reserved (N : ℕ+) : (Child N ⊕ Edge N) ↪ Edge (N*2) where
  toFun := Sum.elim (branch N) (Haar.straight N)
  inj' := by
    rintro (p|p) (q|q) h
    · exact congrArg Sum.inl ((branch N).injective h)
    · exact (separate q ⟨p,h⟩).elim
    · exact (separate p ⟨q,h.symm⟩).elim
    · exact congrArg Sum.inr ((Haar.straight N).injective h)

abbrev Free (N : ℕ+) := {e : Edge (N*2) // e ∉ range (reserved N)}

def slot (N : ℕ+) : Free N ↪ Edge (N*2) := ⟨Subtype.val,Subtype.val_injective⟩

lemma branch_away (p : Child N) : branch N p ∉ range (slot N) := by
  rintro ⟨e,he⟩
  exact e.property ⟨Sum.inl p,he.symm⟩

lemma straight_away (e : Edge N) : Haar.straight N e ∉ range (slot N) := by
  rintro ⟨p,hp⟩
  exact p.property ⟨Sum.inr e,hp.symm⟩

lemma tree_away (x : Lattice N) (h : Branch b i) : (node x b,i) ∉ range (slot N) := by
  obtain ⟨p,hp⟩ := tree_mem x h
  rw [← hp]
  exact branch_away p

lemma base_away (x : Lattice N) (i : Fin 4) : (fineSite x,i) ∉ range (slot N) := by
  obtain ⟨p,hp⟩ := first x i
  rw [← hp]
  exact branch_away p

lemma cases_edge (e : Edge (N*2)) :
    e ∈ range (branch N) ∨ e ∈ range (Haar.straight N) ∨ e ∈ range (slot N) := by
  by_cases he : e ∈ range (reserved N)
  · obtain ⟨p|p,rfl⟩ := he
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr (Or.inl ⟨p,rfl⟩)
  exact Or.inr (Or.inr ⟨⟨e,he⟩,rfl⟩)

lemma card_sites (N : ℕ+) : Fintype.card (Lattice N) = N.val ^ 4 := by simp [Paper.Lattice,ZMod.card]

lemma card_child (N : ℕ+) : Fintype.card (Child N) = 15 * N.val ^ 4 := by
  have h : Fintype.card {b : Bit // b ≠ root} = 15 := by
    rw [Fintype.card_subtype_compl (fun b : Bit => b = root),Whitney.sixteen]
    simp
  rw [Fintype.card_prod,card_sites,h,mul_comm]

theorem card_free (N : ℕ+) : Fintype.card (Free N) = 45 * N.val ^ 4 := by
  rw [Fintype.card_subtype_compl (fun e => e ∈ range (reserved N)),
    ← Fintype.card_congr (Equiv.ofInjective (reserved N) (reserved N).injective),Fintype.card_sum,card_child]
  simp only [Edge,Fintype.card_prod,card_sites,Fintype.card_fin,PNat.mul_coe,show (2:ℕ+).val = 2 by rfl,
    mul_pow]
  omega

end ChargeLimit.TreeHaar
