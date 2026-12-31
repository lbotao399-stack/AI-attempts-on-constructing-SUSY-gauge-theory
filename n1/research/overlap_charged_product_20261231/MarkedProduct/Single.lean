import MarkedProduct.Grid

/-! The finite block uses the same period and cutoff in all offsets. It is selected only after the constants in the price bound have been fixed. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h a b B : ℝ} {l : Chart} {d : ℕ} {r : Rates}

def Signal (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (l : Chart) (b B : ℝ) (m i N : ℕ) : Prop :=
  b ≤ ‖(finite R n f g h l m i N).plus‖ ∧ ‖(finite R n f g h l m i N).plus‖ ≤ B

theorem block (s : Selection R) (hd : d ≤ 21) (p : 0 < h) (pb : 0 < b)
    (e : l.tier = tier a h r.L)
    (y : Along (Realized r l)) (v : Along (Signal R n f g h l b B)) :
    Single R n f g h s.p s.c d := by
  obtain ⟨K,k,_,w⟩ := thresholds r a p
  refine ⟨b,B,K,pb,k,fun D _ M => ?_⟩
  obtain ⟨M₀,t⟩ := eventually_atTop.mp (w D)
  obtain ⟨m,g,hg⟩ := simultaneous (y.and v) (max M₀ M)
  refine ⟨m,le_of_max_le_right g,(pass_down s hg).mono fun _ z => z.mono fun _ f' j a' => ?_⟩
  have j' : j < 21 := a'.elim (fun u => by rw [u]; decide) (fun u => u.trans_le hd)
  obtain ⟨x,u⟩ := f' ⟨j,j'⟩
  change Realized r l (m+j) _ _ at x
  have fixed := t (m+j) ((le_of_max_le_left g).trans (Nat.le_add_right _ j))
  rw [← e] at fixed
  obtain ⟨lo,hi⟩ := fixed _ _ _ x
  refine ⟨_,lo,?_,fun z' => ⟨?_,?_⟩⟩
  · rw [grid_read]
    exact u.2
  · simpa only [z', Nat.add_zero,len] using hi
  · rw [grid_read]
    exact u.1

theorem single_source {P : Programme} (t : TimeOrdered ![f,g]) (p : 0 < h) (pb : 0 < b)
    (e : l.tier = tier a h r.L)
    (y : Along (Realized r l)) (v : Along (Signal P.R n f g h l b B)) :
    SingleTest P n :=
  fun s _ => ⟨f,g,t,h,p,block s (min_le_right _ _) p pb e y v⟩

end MarkedProduct

#print axioms MarkedProduct.block
#print axioms MarkedProduct.single_source
