import ActualFirstPermittedCompoundTreeUltra432
import ActualFirstOrderedRouteLength432

/-! Exact before-period path length of the original permitted hard+
soft generated compound tree. Each hard local route has at most four
bits; reroot at actual entry deletes a first half or adds one return.
Every MID step pays at most five hard internal reads plus its own
designated second link, then final entry route. Actual centered MID
cell radius L gives 4L bound. No arbitrary F.bound or fitted tree. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
set_option maxHeartbeats 3000000
open scoped BigOperators
noncomputable section

variable (N M:ℕ+)(L:ℕ)

theorem actualFirstPermittedHardLocalLength432(tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(eps:ActualHardCellBits432):
    (actualHardLocalRoute432 N tag m eps).length≤4:=by
  unfold actualHardLocalRoute432
  rw [actualOrderedLiftLength]
  calc
    _≤∑i:Fin 4,1:=by
      apply Finset.sum_le_sum
      intro i _
      simp
      exact Nat.le_of_lt_succ (eps i).isLt
    _=_:=by simp

theorem actualFirstPermittedHardEntryLength432(tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(eps:ActualHardCellBits432):
    (actualHardEntryRoute432 N tag m entry eps).length≤5:=by
  have hp:=actualFirstPermittedHardLocalLength432 N tag m eps
  cases entry with
  | none=>exact hp.trans (by decide)
  | some i=>
    unfold actualHardEntryRoute432
    dsimp
    split
    · have htail : (actualHardLocalRoute432 N tag m eps).tail.length ≤ (actualHardLocalRoute432 N tag m eps).length := by
        cases actualHardLocalRoute432 N tag m eps <;> simp
      exact htail.trans (hp.trans (by decide))
    · simp only [List.length_cons]
      omega

theorem actualFirstPermittedCompoundThroughLength432(tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p:List Step):
    (actualCompoundThrough432 N tag m entry p).length≤6*p.length:=by
  induction p generalizing m entry with
  | nil=>simp [actualCompoundThrough432]
  | cons s p ih=>
    simp only [actualCompoundThrough432,List.length_append,List.length_cons,List.length_nil]
    have h1:=actualFirstPermittedHardEntryLength432 N tag m entry
      (actualHardEntryBits432 (actualCompoundExit432 s))
    have h2:=ih (actualOccupiedPaperEnd m s) (actualCompoundEntry432 s)
    omega

theorem actualFirstPermittedCompoundFullLength432(tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p:List Step)(eps:ActualHardCellBits432):
    (actualCompoundFullRoute432 N tag m entry p eps).length≤6*p.length+5:=by
  unfold actualCompoundFullRoute432
  rw [List.length_append]
  exact Nat.add_le_add (actualFirstPermittedCompoundThroughLength432 N tag m entry p)
    (actualFirstPermittedHardEntryLength432 N tag _ _ eps)

theorem actualFirstPermittedMIDCellLength432(tag:ActualPermittedMIDTreeTag432 M)
    (u:Paper.Lattice M)(r:ActualMIDCellOffset432 L):
    (actualPermittedMIDTreeCellRoute432 M L tag u r).length≤4*L:=by
  unfold actualPermittedMIDTreeCellRoute432
  rw [actualOrderedLiftLength]
  calc
    _≤∑i:Fin 4,L:=by
      apply Finset.sum_le_sum
      intro i _
      have hr:((r i).val:ℤ)<(L:ℤ):=by exact_mod_cast (r i).isLt
      have h0:0≤((r i).val:ℤ):=by positivity
      have hm:(L-1)/2≤L:=by omega
      have hm' : (((L-1)/2:ℕ):ℤ)≤(L:ℤ):=by exact_mod_cast hm
      have hmn:0≤(((L-1)/2:ℕ):ℤ):=by positivity
      have h:|((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)|≤(L:ℤ):=abs_le.mpr (by omega)
      rw [←Int.natCast_natAbs] at h
      exact_mod_cast h
    _=_:=by simp

theorem actualFirstPermittedCompoundRouteLength432(hL:0<L)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2)):
    (actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag x).length≤24*L+5:=by
  unfold actualPermittedCompoundRoute432
  dsimp only
  have hp:=actualFirstPermittedCompoundFullLength432 N hardTag
    (actualPermittedMIDTreeRoot432 N M L cutN (hardMidParent N x)) none
    (actualPermittedMIDTreeRoute432 N M L hL cutN midTag (hardMidParent N x))
    (actualHardCellBits432 N x)
  have hm:=actualFirstPermittedMIDCellLength432 M L midTag
    (actualMIDCellParent432 N M L cutN (hardMidParent N x))
    (actualMIDCellOffset432 N L hL cutN (hardMidParent N x))
  change (actualPermittedMIDTreeRoute432 N M L hL cutN midTag (hardMidParent N x)).length≤4*L at hm
  omega

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPermittedCompoundRouteLength432
