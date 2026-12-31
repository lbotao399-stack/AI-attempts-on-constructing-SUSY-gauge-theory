import ChargedWave.Menu

/-! Pass from the same finite observations to the two exact tests with the original order of selections. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test} {h : ℝ}

theorem menu_tests {d : ℕ} (hd : d ≤ 21) (s : Selection R) (z : Shift)
    (v : Menu R n f g h s.p s.c) :
    rawBlocks s z n.φ n.φb f g h d ∧ rawHigh s z n.φ n.φb f g h := by
  obtain ⟨b,c,B,K,r,k,u⟩ := v
  constructor
  · intro ε p M
    obtain ⟨D,o,price⟩ := enough p B
    obtain ⟨m,hm,x⟩ := u D o M
    refine ⟨m,hm,x.mono (fun i t => t.mono (fun N y j => ?_))⟩
    obtain ⟨w,v,a,l,j',_⟩ := y ⟨j.val,j.isLt.trans_le hd⟩
    exact low z a o price l j'
  intro ρ p q C t
  obtain ⟨M,w⟩ := eventually_atTop.1 (beat p q C K k r)
  obtain ⟨m,hm,x⟩ := u 1 one_pos M
  refine ⟨m,x.mono (fun i e => e.mono (fun N y => ?_))⟩
  obtain ⟨w',v,a,_,_,l⟩ := y 0
  exact high z a (by positivity : 0 < C * ρ^m) (l rfl) (w m hm)

def Selected (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f,g] ∧
    ∃ h : ℝ, 0 < h ∧ Menu P.R n f g h s.p s.c

theorem native {P : Programme} (a : Selected P n) : NativePair P n := by
  intro s e
  obtain ⟨f,g,o,h,p,m⟩ := a s e
  exact ⟨f,g,o,h,p,menu_tests (min_le_right _ _) s 0 m⟩

end ChargedWave

#print axioms ChargedWave.menu_tests
#print axioms ChargedWave.native
