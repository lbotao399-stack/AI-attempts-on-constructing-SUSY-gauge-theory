import ChargeLimit.ForestUnique
import ChargeLimit.HaarLiteral

/-! The fifteen tree coordinates per block are indexed by their distinct nonroot endpoints. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

abbrev Child (N : ℕ+) := Lattice N × {b : Bit // b ≠ root}

def site (p : Child N) := node p.1 p.2.val

lemma site_inj : Function.Injective (site (N:=N)) := by
  intro p q h
  obtain ⟨hx,hb⟩ := Whitney.node_eq h
  exact Prod.ext hx (Subtype.ext hb)

def parent (p : Child N) : Edge (N*2) :=
  let i := top p.2.val p.2.property
  (node p.1 (lo p.2.val i),i)

lemma endpoint (p : Child N) : (parent p).1 + unitStep (parent p).2 = site p := by
  simp only [parent,site]
  rw [Whitney.step_lo p.1 (Whitney.lo_self _ _),Forest.hi_lo (Forest.top_on p.2.property)]

def branch (N : ℕ+) : Child N ↪ Edge (N*2) where
  toFun := parent
  inj' := by
    intro p q h
    apply site_inj
    rw [← endpoint,h,endpoint]

lemma child (p : Child N) :
    ∃ x b i, Branch b i ∧ branch N p = (node x b,i) :=
  ⟨p.1,_,_,Forest.top_branch p.2.property,rfl⟩

lemma tree_mem (x : Lattice N) (h : Branch b i) :
    (node x b,i) ∈ range (branch N) := by
  refine ⟨(x,⟨hi b i,Forest.Branch.not_root b i⟩),?_⟩
  change parent _ = _
  simp only [parent,h.top_hi,Forest.lo_hi,Whitney.lo_eq h.low]

lemma first (x : Lattice N) (i : Fin 4) : (fineSite x,i) ∈ range (branch N) := by
  rw [← Whitney.at_root]
  exact tree_mem x (fun _ _ => rfl)

lemma separate (e : Edge N) : Haar.straight N e ∉ range (branch N) := by
  rintro ⟨p,hp⟩
  obtain ⟨x,b,i,hb,h⟩ := child p
  have he : (node x b,i) = (fineSite e.1 + unitStep e.2,e.2) := h.symm.trans hp
  have hi : i = e.2 := congrArg Prod.snd he
  have hs : node x b = fineSite e.1 + unitStep e.2 := congrArg Prod.fst he
  rw [← Whitney.at_root,Whitney.step_lo _ (show root e.2 = false by rfl)] at hs
  have hq := hb.low
  rw [(Whitney.node_eq hs).2,hi,Whitney.hi_self] at hq
  contradiction

end ChargeLimit.TreeHaar
