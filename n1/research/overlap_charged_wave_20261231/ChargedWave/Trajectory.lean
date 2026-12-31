import ChargedWave.Blocks

/-! Before selecting a limit, it suffices to estimate one tier at a time in cutoff, period, then tier order. -/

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

def Along (p : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop, p m i N

theorem Along.mono {p r : ℕ → ℕ → ℕ → Prop} (v : Along p)
    (e : ∀ m i N, p m i N → r m i N) : Along r :=
  Eventually.mono v fun m u => u.mono fun i h' => h'.mono (e m i)

theorem Along.and {p r : ℕ → ℕ → ℕ → Prop} (v : Along p) (u : Along r) :
    Along fun m i N => p m i N ∧ r m i N := by
  unfold Along at *
  exact (v.and u).mono fun _ z => (z.1.and z.2).mono fun _ w => w.1.and w.2

theorem simultaneous {p : ℕ → ℕ → ℕ → Prop} (v : Along p) (M : ℕ) :
    ∃ m ≥ M, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ j : Fin 21, p (m+j.val) i N := by
  obtain ⟨m₀,s⟩ := eventually_atTop.mp v
  refine ⟨max m₀ M, le_max_right _ _, ?_⟩
  have t := eventually_all.mpr (fun j : Fin 21 => s (max m₀ M+j.val)
    ((le_max_left _ _).trans (Nat.le_add_right _ _)))
  exact t.mono fun _ w => eventually_all.mpr w

def Source (R : Renormalization tr) (n : Names) : Prop :=
  ∃ f g : Test, TimeOrdered ![f,g] ∧ ∃ h : ℝ, 0 < h ∧
    ∃ (l : Chart) (a A C b c B : ℝ), 0 < a ∧ 0 < c ∧
      Along (Valid R n f g h l a A C b c B)

theorem source_tested {P : Programme} (v : Source P.R n) : Tested P n := by
  obtain ⟨f',g',o,h',q,l',a',A',C',b',c',B',p,r,w⟩ := v
  intro s _
  refine ⟨f',g',o,h',q,l',a',A',C',b',c',B',p,r,fun M => ?_⟩
  obtain ⟨m,t,y⟩ := simultaneous w M
  exact ⟨m,t,pass_down s y⟩

theorem source_native {P : Programme} (v : Source P.R n) : NativePair P n :=
  native_of_blocks (source_tested v)

end ChargedWave

#print axioms ChargedWave.Along.mono
#print axioms ChargedWave.Along.and
#print axioms ChargedWave.simultaneous
#print axioms ChargedWave.source_tested
#print axioms ChargedWave.source_native
