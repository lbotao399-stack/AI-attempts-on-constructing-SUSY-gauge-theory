import ActualRelativeCellSteps

/-! Genuine unitary path sort for the actual ratio-two increasing
root tree. Every internal edge is bounded by at most three actual
fine plaquette chords, with no small-link hypothesis. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
variable (N : ℕ+)

def transverseSet (d : Bits) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun j=> j≠i ∧ d j=1)
def transverseCount (d : Bits) (i : Fin 4) : ℕ := (transverseSet d i).card

theorem transverseCount_le (d : Bits) (i : Fin 4) : transverseCount d i≤3 := by
  have h : transverseSet d i ⊆ (Finset.univ : Finset (Fin 4)).erase i := by
    intro j hj
    simp only [transverseSet,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    simp [hj.1]
  unfold transverseCount
  exact (Finset.card_le_card h).trans (by simp)

theorem transverseSet_clear (d : Bits) (i j : Fin 4) :
    transverseSet (clearDigit d j) i = (transverseSet d i).erase j := by
  ext k
  simp only [transverseSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  by_cases h:k=j
  · subst k
    simp [clearDigit]
  · simp [clearDigit,h]

theorem transverseCount_clear (d : Bits) (i j : Fin 4) (hji : j≠i) (hj : d j=1) :
    transverseCount (clearDigit d j) i+1=transverseCount d i := by
  unfold transverseCount
  rw [transverseSet_clear]
  apply Finset.card_erase_add_one
  simp [transverseSet,hji,hj]

def TreeFixed (U : Paper.GaugeField (N*2)) : Prop :=
  ∀ e : FineLink N,rootTree N e→U e=1

theorem treeSlice_fixed (F : FreeField N) (V : Paper.GaugeField N) :
    TreeFixed N (treeSlice N F V) := treeSlice_at_tree N F V

def FineCap (U : Paper.GaugeField (N*2)) (ε : ℝ) : Prop :=
  ∀ x i j, i≠j → Paper.size (Paper.plaquette U x i j)≤ε

theorem su2_size_one : Paper.size (1:Paper.SU2)=0 := by
  simp [Paper.size]

theorem su2_size_nonneg (u : Paper.SU2) : 0≤Paper.size u := norm_nonneg _

/-- One actual noncommuting square moves the i-link across j. Both
orientations and periodic boundaries are literal. -/
theorem upperLink_square (U : Paper.GaugeField (N*2)) (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    U (y+Paper.unitStep j,i) =
      (U (y,j))⁻¹ * Paper.plaquette U y j i * U (y,i) * U (y+Paper.unitStep i,j) := by
  unfold Paper.plaquette
  group

/-- An internal i-edge can be moved down past each higher occupied digit;
both horizontal j-links of each such square are literal tree links.
The estimate is sharper than three caps if there are fewer other digits. -/
theorem interior_chord_rank (U : Paper.GaugeField (N*2)) (hT : TreeFixed N U)
    (ε : ℝ) (hε : 0≤ε) (hcap : FineCap N U ε) (x : Paper.Lattice N) (i : Fin 4) :
    ∀ d : Bits, d i=0 →
      Paper.size (U (cellDecode N (x,d),i))≤(transverseCount d i:ℝ)*ε := by
  have aux : ∀ n : ℕ, ∀ d : Bits, transverseCount d i=n → d i=0 →
      Paper.size (U (cellDecode N (x,d),i))≤(n:ℝ)*ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro d hn hd
      by_cases hh : ∀ j, i<j→d j=0
      · rw [hT _ ((decode_tree_iff N x d i).mpr ⟨hd,hh⟩),su2_size_one]
        positivity
      · push Not at hh
        obtain ⟨j0,hj0,hj0nz⟩ := hh
        have hj01 : d j0=1 := by
          by_contra h
          exact hj0nz (digit_ne_one_zero d j0 h)
        let s : Finset (Fin 4) := Finset.univ.filter (fun k=>d k=1)
        have hj0s : j0∈s := by simp [s,hj01]
        have hsn : s.Nonempty := ⟨j0,hj0s⟩
        let j := s.max' hsn
        have hjs : j∈s := Finset.max'_mem _ _
        have hj1 : d j=1 := by simpa [s] using hjs
        have hij : i<j := lt_of_lt_of_le hj0 (Finset.le_max' _ _ hj0s)
        have hmax : ∀ k, j<k → d k=0 := by
          intro k hk
          apply digit_ne_one_zero
          intro hk1
          have hks : k∈s := by simp [s,hk1]
          exact (not_le_of_gt hk) (Finset.le_max' _ _ hks)
        let d' := clearDigit d j
        have hd'j : d' j=0 := by simp [d',clearDigit]
        have hd'i : d' i=0 := by simp [d',clearDigit,hij.ne,hd]
        have hd'high : ∀ k,j<k→d' k=0 := by
          intro k hk
          simp [d',clearDigit,ne_of_gt hk,hmax k hk]
        have hr := transverseCount_clear d i j (Ne.symm hij.ne) hj1
        change transverseCount d' i+1=transverseCount d i at hr
        have hprev := ih (transverseCount d' i) (by omega) d' rfl hd'i
        let y := cellDecode N (x,d')
        have hyj : y+Paper.unitStep j=cellDecode N (x,d) := by
          change cellDecode N (x,d')+Paper.unitStep j=_
          rw [decode_internal_step N x d' j hd'j]
          change cellDecode N (x,setDigit (clearDigit d j) j)=_
          rw [digit_reinsert d j hj1]
        have hyi : y+Paper.unitStep i=cellDecode N (x,setDigit d' i) :=
          decode_internal_step N x d' i hd'i
        have hjleft : U (y,j)=1 := hT _ ((decode_tree_iff N x d' j).mpr ⟨hd'j,hd'high⟩)
        have hjright : U (y+Paper.unitStep i,j)=1 := by
          rw [hyi]
          apply hT
          apply (decode_tree_iff N x (setDigit d' i) j).mpr
          refine ⟨by simp [setDigit,Ne.symm hij.ne,hd'j],?_⟩
          intro k hk
          have hki : k≠i := ne_of_gt (lt_trans hij hk)
          simp [setDigit,hki,hd'high k hk]
        have hmove := upperLink_square N U y i j
        rw [hjleft,hjright] at hmove
        simp only [inv_one,one_mul,mul_one] at hmove
        rw [←hyj,hmove]
        have hsum := Paper.size_mul (Paper.plaquette U y j i) (U (y,i))
        have hp := hcap y j i (Ne.symm hij.ne)
        change Paper.size (U (y,i))≤(transverseCount d' i:ℝ)*ε at hprev
        have hr' : (transverseCount d' i:ℝ)+1=(n:ℝ) := by exact_mod_cast (hr.trans hn)
        calc
          _ ≤ Paper.size (Paper.plaquette U y j i)+Paper.size (U (y,i)) := hsum
          _ ≤ ε+(transverseCount d' i:ℝ)*ε := add_le_add hp hprev
          _ = (n:ℝ)*ε := by rw [←hr']; ring
  exact fun d hd=>aux (transverseCount d i) d rfl hd

theorem interior_chord (U : Paper.GaugeField (N*2)) (hT : TreeFixed N U)
    (ε : ℝ) (hε : 0≤ε) (hcap : FineCap N U ε) (x : Paper.Lattice N)
    (d : Bits) (i : Fin 4) (hi : d i=0) :
    Paper.size (U (cellDecode N (x,d),i))≤3*ε := by
  have h := interior_chord_rank N U hT ε hε hcap x i d hi
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast transverseCount_le d i) hε)

end
end Step17Source.Occupied.HardTwo
