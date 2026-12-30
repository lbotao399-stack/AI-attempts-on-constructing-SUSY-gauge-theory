import ActualRelativeInternalBound

/-! Literal crossing-link comparison against the same coarse two-hop
holonomy. Uses genuine internal edge estimates and actual square
relations, not a reference copied into the physical weight. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
variable (N : ℕ+)

theorem treeFixed_second (U : Paper.GaugeField (N*2)) (hT : TreeFixed N U)
    (x : Paper.Lattice N) (i : Fin 4) :
    U (Paper.fineSite x+Paper.unitStep i,i)=Paper.fermionLinks U (x,i) := by
  change U (secondLink N (x,i))=U (firstLink N (x,i))*U (secondLink N (x,i))
  rw [hT _ (first_rootTree N (x,i)),one_mul]

/-- The same actual square yields the anchored crossing discrepancy;
the final factor is conjugated by the literal coarse reference. -/
theorem crossing_square_difference (U : Paper.GaugeField (N*2))
    (y : Paper.Lattice (N*2)) (i j : Fin 4) (v : Paper.SU2) :
    U (y+Paper.unitStep j,i)*v⁻¹ =
      ((U (y,j))⁻¹ * Paper.plaquette U y j i) *
        (U (y,i)*v⁻¹) * (v*U (y+Paper.unitStep i,j)*v⁻¹) := by
  rw [upperLink_square N U y i j]
  group

theorem crossing_chord_rank (U : Paper.GaugeField (N*2)) (hT : TreeFixed N U)
    (ε : ℝ) (hε : 0≤ε) (hcap : FineCap N U ε) (x : Paper.Lattice N) (i : Fin 4) :
    ∀ d : Bits, d i=1 →
      Paper.size (U (cellDecode N (x,d),i)*(Paper.fermionLinks U (x,i))⁻¹)≤
        7*(transverseCount d i:ℝ)*ε := by
  let v := Paper.fermionLinks U (x,i)
  have aux : ∀ n : ℕ, ∀ d : Bits, transverseCount d i=n → d i=1 →
      Paper.size (U (cellDecode N (x,d),i)*v⁻¹)≤7*(n:ℝ)*ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro d hn hd
      by_cases hh : ∀ j, j≠i → d j=0
      · have he : d=onlyDigit i := by
          funext j
          by_cases hj:j=i
          · subst j; simp [onlyDigit,setDigit,hd]
          · simp [onlyDigit,setDigit,hj,hh j hj]
        rw [he,decode_only,treeFixed_second N U hT x i]
        change Paper.size (v*v⁻¹)≤_
        rw [mul_inv_cancel,su2_size_one]
        positivity
      · push Not at hh
        obtain ⟨j,hji,hjnz⟩ := hh
        have hj1 : d j=1 := by
          by_contra h
          exact hjnz (digit_ne_one_zero d j h)
        let d' := clearDigit d j
        have hd'j : d' j=0 := by simp [d',clearDigit]
        have hd'i : d' i=1 := by simp [d',clearDigit,Ne.symm hji,hd]
        have hr := transverseCount_clear d i j hji hj1
        change transverseCount d' i+1=transverseCount d i at hr
        have hprev := ih (transverseCount d' i) (by omega) d' rfl hd'i
        let y := cellDecode N (x,d')
        have hyj : y+Paper.unitStep j=cellDecode N (x,d) := by
          change cellDecode N (x,d')+Paper.unitStep j=_
          rw [decode_internal_step N x d' j hd'j]
          change cellDecode N (x,setDigit (clearDigit d j) j)=_
          rw [digit_reinsert d j hj1]
        have hleft : Paper.size (U (y,j))≤3*ε :=
          interior_chord N U hT ε hε hcap x d' j hd'j
        have hyi : y+Paper.unitStep i=cellDecode N (x+Paper.unitStep i,clearDigit d' i) :=
          decode_crossing_step N x d' i hd'i
        have hdrj : clearDigit d' i j=0 := by simp [clearDigit,hji,hd'j]
        have hright : Paper.size (U (y+Paper.unitStep i,j))≤3*ε := by
          rw [hyi]
          exact interior_chord N U hT ε hε hcap (x+Paper.unitStep i) (clearDigit d' i) j hdrj
        rw [←hyj,crossing_square_difference]
        let a := (U (y,j))⁻¹
        let p := Paper.plaquette U y j i
        let b := U (y,i)*v⁻¹
        let c := v*U (y+Paper.unitStep i,j)*v⁻¹
        change Paper.size (a*p*b*c)≤7*(n:ℝ)*ε
        have hsum1 := Paper.size_mul a p
        have hsum2 := Paper.size_mul (a*p) b
        have hsum3 := Paper.size_mul (a*p*b) c
        have ha : Paper.size a≤3*ε := by
          change Paper.size ((U (y,j))⁻¹)≤_
          rw [Paper.size_inv]
          exact hleft
        have hp : Paper.size p≤ε := hcap y j i hji
        have hb : Paper.size b≤7*(transverseCount d' i:ℝ)*ε := hprev
        have hc : Paper.size c≤3*ε := by
          change Paper.size (v*U (y+Paper.unitStep i,j)*v⁻¹)≤_
          rw [Paper.size_conj]
          exact hright
        have hr' : (transverseCount d' i:ℝ)+1=(n:ℝ) := by exact_mod_cast (hr.trans hn)
        calc
          _ ≤ Paper.size a+Paper.size p+Paper.size b+Paper.size c := by linarith
          _ ≤ 3*ε+ε+7*(transverseCount d' i:ℝ)*ε+3*ε := by linarith
          _ = 7*(n:ℝ)*ε := by rw [←hr']; ring
  exact fun d hd=>aux (transverseCount d i) d rfl hd

theorem crossing_chord (U : Paper.GaugeField (N*2)) (hT : TreeFixed N U)
    (ε : ℝ) (hε : 0≤ε) (hcap : FineCap N U ε) (x : Paper.Lattice N)
    (d : Bits) (i : Fin 4) (hi : d i=1) :
    Paper.size (U (cellDecode N (x,d),i)*(Paper.fermionLinks U (x,i))⁻¹)≤21*ε := by
  have h := crossing_chord_rank N U hT ε hε hcap x i d hi
  have hr : (transverseCount d i:ℝ)≤3 := by exact_mod_cast transverseCount_le d i
  exact h.trans (by nlinarith)

end
end Step17Source.Occupied.HardTwo
