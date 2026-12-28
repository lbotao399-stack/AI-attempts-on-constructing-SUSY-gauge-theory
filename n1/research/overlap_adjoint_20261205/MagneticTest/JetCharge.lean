import JetEmpty

/-!
# Exactly the additional word cost of the two sources, including a shared hit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

def JetWord.extra (z : JetWord n) := wordCost 1 z.left + wordCost 1 z.right + wordCost 1 z.both

theorem jet_price_split (z : JetWord n) : z.cost = wordCost 1 z.empty + z.extra := by
  simp [JetWord.cost,JetWord.extra,add_assoc]

def extraHits {ι : Type} (t : ι → JetWord n) (l : List ι) :=
  (l.map fun i => (t i).extra).sum

theorem jet_hits_split {ι : Type} (t : ι → JetWord n) (l : List ι) :
    jetHits t l = hitCost (fun i => (t i).empty) l + extraHits t l := by
  induction l with
  | nil => simp [jetHits,hitCost,extraHits]
  | cons i l ih =>
    change (t i).cost + jetHits t l =
      (wordCost 1 (t i).empty + hitCost (fun i => (t i).empty) l) + ((t i).extra + extraHits t l)
    rw [ih,jet_price_split]
    ring

theorem jet_budget (t : TaggedJet n) :
    t.fullCost = t.price + (t.series.extra + extraHits t.gas t.members) := by
  simp only [TaggedJet.fullCost,Tagged.price,jet_price_split,jet_hits_split,t.same,t.unmarked]
  ring

def TaggedJet.emptyRead [NeZero n] (t : TaggedJet n) (k : ℕ) :=
  (⟪plusKet n,t.insert k (t.words k).empty⟫_ℂ).re

def TaggedJet.pairRead [NeZero n] (t : TaggedJet n) (k : ℕ) :=
  (⟪plusKet n,t.insert k (t.words k).both⟫_ℂ).re

theorem empty_same [NeZero n] (t : TaggedJet n) (k : ℕ) :
    t.emptyRead k = t.read k := by rw [TaggedJet.emptyRead,jet_empty_vector]; rfl

theorem pair_absolute [NeZero n] {t : TaggedJet n} {M d : ℝ}
    (a : AtSites t.toTagged M) (b : t.series.extra + extraHits t.gas t.members ≤ d)
    (k : ℕ) : |t.pairRead k| ≤ Real.exp (M*(n:ℝ)^4) * Real.exp d := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [plus_unit,one_mul,←Real.exp_add]
  exact (jet_vector t k).trans (Real.exp_le_exp.mpr ((jet_budget t).trans_le
    (add_le_add (price_by_site a) b)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.jet_price_split
#print axioms XuGap.MagneticGrid.jet_hits_split
#print axioms XuGap.MagneticGrid.jet_budget
#print axioms XuGap.MagneticGrid.empty_same
#print axioms XuGap.MagneticGrid.pair_absolute
