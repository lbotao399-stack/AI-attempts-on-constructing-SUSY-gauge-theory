import ChargedWave.Window
import ChargedWave.Tests

/-! The price ceiling is needed at the first offset. The two comparisons use the identical ordered lattice observations. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}
  {f g : Test} {h a A C b c B : ℝ} {l : Chart}

def Valid (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (l : Chart) (a A C b c B : ℝ) (m i N : ℕ) : Prop :=
  Window l a A C m i N ∧ Bounds (finite R n f g h l m i N) b c B

theorem block_good {m i N M : ℕ} {D : ℝ}
    (z : ∀ j : Fin 21, Valid R n f g h l a A C b c B (m+j.val) i N)
    (pa : 0 < a) (w : ∀ t : ℕ, M ≤ t → D ≤ floorRate a C * ((t:ℝ)+1)) (d : M ≤ m) :
    Good R n f g h b c B (Real.exp C * A) 1 D m i N := by
  intro j
  obtain ⟨v,u⟩ := z j
  obtain ⟨p,q,r,x,y,s⟩ := finite_row v u pa
  have t := w (m+j.val) (d.trans (Nat.le_add_right _ _))
  refine ⟨p,q,r,t.trans x,t.trans y,?_⟩
  intro e
  simpa only [e,Nat.add_zero,pow_one] using s

def Blocks (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ) (p e : ℕ → ℕ) : Prop :=
  ∃ (l : Chart) (a A C b c B : ℝ), 0 < a ∧ 0 < c ∧
    ∀ M : ℕ, ∃ m ≥ M, ∃ᶠ i in atTop, ∃ᶠ N in atTop, ∀ j : Fin 21,
      Valid R n f g h l a A C b c B (m+j.val) (p i) (e N)

theorem blocks_menu {p e : ℕ → ℕ} (z : Blocks R n f g h p e) : Menu R n f g h p e := by
  obtain ⟨l,a,A,C,b,c,B,pa,pc,v⟩ := z
  refine ⟨b,c,B,Real.exp C * A,pc,1,fun D _ Q => ?_⟩
  obtain ⟨M,t⟩ := after_price pa C D
  obtain ⟨m,hm,u⟩ := v (max M Q)
  exact ⟨m,le_of_max_le_right hm,u.mono fun _ x => x.mono fun _ y =>
    block_good y pa t (le_of_max_le_left hm)⟩

def Tested (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f,g] ∧
    ∃ h : ℝ, 0 < h ∧ Blocks P.R n f g h s.p s.c

theorem native_of_blocks {P : Programme} (v : Tested P n) : NativePair P n := by
  apply native
  intro s e
  obtain ⟨f,g,o,h,p,q⟩ := v s e
  exact ⟨f,g,o,h,p,blocks_menu q⟩

end ChargedWave

#print axioms ChargedWave.block_good
#print axioms ChargedWave.blocks_menu
#print axioms ChargedWave.native_of_blocks
