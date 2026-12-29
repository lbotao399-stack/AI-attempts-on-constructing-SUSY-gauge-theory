import XuGap.Sprint01FixedInput

/-!
# One exterior ket for the entire eight-slot regression

Use the centered coefficient chart on the original exterior algebra.
Each oriented cell supplies c times its empty coefficient and s times
its occupied pair. The identities below are proved by right contraction.
-/
noncomputable section
namespace XuGap.Sprint01.Fixed
open XuGap.Sprint01 XuGap.OriginalMeasure.Occupied
open scoped Matrix

def chartRead : Readout Idx (Ket Idx) where
  X i := pull (raw (unitRow i))
  T j := pull (remove (fun i => N i j))
  L := { toFun := fun V => V 1
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  N := N
  kill j v := by
    change v (remove (fun i => N i j) 1) = 0
    rw [remove_empty, map_zero]
  move i j v := by
    apply LinearMap.ext
    intro a
    simp only [pull_apply, remove_raw, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, unitRow, dotProduct_single, mul_one]

def cell (p q : Idx) (V : Ket Idx) : Ket Idx :=
  c • V + s • pull (remove (unitRow q)) (pull (remove (unitRow p)) V)

theorem cellEval (p q : Idx) (V : Ket Idx) (a : Bra Idx) :
    cell p q V a = c*V a + s*V (remove (unitRow p) (remove (unitRow q) a)) := rfl

theorem vacCell (p q : Idx) (V : Ket Idx) : cell p q V 1 = c*V 1 := by
  rw [cellEval, remove_empty, map_zero, map_zero, mul_zero, add_zero]

theorem edgeEntry (p q i j : Idx) :
    edge p q i j = (if p = i then 1 else 0)*(if q = j then 1 else 0) -
      (if q = i then 1 else 0)*(if p = j then 1 else 0) := by
  simp [edge, ite_and, ite_mul, eq_comm]
  split_ifs <;> rfl

theorem cellPair (p q : Idx) (V : Ket Idx) (i j : Idx) :
    chartRead.pair (cell p q V) i j = c * chartRead.pair V i j + s * edge p q i j * V 1 := by
  change cell p q V (raw (unitRow j) (raw (unitRow i) 1)) =
    c * V (raw (unitRow j) (raw (unitRow i) 1)) + s * edge p q i j * V 1
  simp only [cellEval, edgeEntry, remove_raw, unit_pairing, remove_empty, map_sub,
    map_smul, map_zero, sub_zero, smul_eq_mul]
  ring

theorem cellFour (p q : Idx) (V : Ket Idx) (w i j k : Idx) :
    chartRead.four (cell p q V) w i j k = c * chartRead.four V w i j k +
      s * Readout.singles (edge p q) (chartRead.pair V) w i j k := by
  have tw (a b : Idx) : chartRead.pair V a b = V (raw (unitRow b) (raw (unitRow a) 1)) := rfl
  have fo (X : Ket Idx) : chartRead.four X w i j k =
      X (raw (unitRow k) (raw (unitRow j) (raw (unitRow i) (raw (unitRow w) 1)))) := rfl
  simp only [fo, Readout.singles, tw, cellEval, edgeEntry, remove_raw, unit_pairing,
    remove_empty, map_sub, map_smul, map_zero, sub_zero, smul_eq_mul]
  ring

theorem emptyPair (i j : Idx) : chartRead.pair unitSource i j = 0 :=
  unit_raw (unitRow j) (raw (unitRow i) 1)

theorem emptyFour (w i j k : Idx) : chartRead.four unitSource w i j k = 0 :=
  unit_raw (unitRow k) (raw (unitRow j) (raw (unitRow i) (raw (unitRow w) 1)))

def mixedKet := cell 0 3 (cell 2 1 (cell 4 7 (cell 6 5 unitSource)))

theorem mixedEmpty : chartRead.L mixedKet = Z := by
  change mixedKet 1 = Z
  simp only [mixedKet, vacCell, unit_empty, Z]
  ring

theorem mixedPairs : chartRead.pair mixedKet = P := by
  funext i j
  simp only [mixedKet, cellPair, vacCell, emptyPair, unit_empty, P, Z, K]
  have swap (p q : Idx) : edge q p i j = -edge p q i j := by
    unfold edge
    rw [neg_sub]
  rw [swap 1 2, swap 5 6]
  norm_num [c, s]
  ring

end XuGap.Sprint01.Fixed
end

#print axioms XuGap.Sprint01.Fixed.chartRead
#print axioms XuGap.Sprint01.Fixed.cell
#print axioms XuGap.Sprint01.Fixed.cellEval
#print axioms XuGap.Sprint01.Fixed.vacCell
#print axioms XuGap.Sprint01.Fixed.edgeEntry
#print axioms XuGap.Sprint01.Fixed.cellPair
#print axioms XuGap.Sprint01.Fixed.cellFour
#print axioms XuGap.Sprint01.Fixed.emptyPair
#print axioms XuGap.Sprint01.Fixed.emptyFour
#print axioms XuGap.Sprint01.Fixed.mixedKet
#print axioms XuGap.Sprint01.Fixed.mixedEmpty
#print axioms XuGap.Sprint01.Fixed.mixedPairs
