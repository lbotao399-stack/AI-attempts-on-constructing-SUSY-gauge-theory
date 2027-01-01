import ActualOldNativeSelectedStructuralRowZeroRebound432
import ActualOldFiniteLocalPerturbedRowsRebound432

/-! Exact finite patch perturbation of the original actual old
selected Gram row matrix. Each local flat numerical reference is
the true same physical root/tree direct/noise matrix, possibly
transported back by the actual local color block isometry. The
flat lower, finite structural support and coefficient difference
are the original actual physical receipts; this lemma does not
invent their values. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R][DecidableEq R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
set_option maxHeartbeats 2000000

theorem actualOldSelectedLocalPerturbationDecision432
    [dCol : DecidableEq (ActualOldOrdinaryNativeCol432 N)]
    (A : Rows Col R)
    (rowPatch:Col→Finset R)(colPatch:Col→Finset Col)
    (flat:Col→Matrix R Col ℝ)(Krow Kcol:ℕ)(C δ:ℝ)(hC:0≤C)(hδ:0≤δ)
    (hrow:∀i,(rowPatch i).card≤Krow)(hcol:∀i,(colPatch i).card≤Kcol)
    (hFlat:∀v:Col→ℝ,∀i∈(Win).active,
      (v i)^2≤C*(∑j∈rowPatch i,((flat i *ᵥ v) j)^2))
    (hOutside:∀i j,j∈rowPatch i→∀q,
      q∉colPatch i ∨ q∉(Win).active→((actualFirstSelectedRowMatrix432 (Win) A)-flat i) j q=0)
    (hDiff:∀i j,j∈rowPatch i→∀q∈colPatch i,|((actualFirstSelectedRowMatrix432 (Win) A)-flat i) j q|≤δ)
    (v:Col→ℝ)(i:Col)(hi:i∈(Win).active):
    (v i)^2≤(2*C)*(∑j∈rowPatch i,(((actualFirstSelectedRowMatrix432 (Win) A)*ᵥv) j)^2)+
      (2*C*(Krow:ℝ)*(Kcol:ℝ)*δ^2)*(∑q∈colPatch i,if q∈(Win).active then (v q)^2 else 0):=by
  classical
  letI := dCol
  let P : Finset Col := (colPatch i).filter (fun q=>q∈(Win).active)
  have hP : P.card≤Kcol := (Finset.card_filter_le _ _).trans (hcol i)
  have hOut (j:R)(hj:j∈rowPatch i)(q:Col)(hq:q∉P):
      ((actualFirstSelectedRowMatrix432 (Win) A)-flat i) j q=0:=by
    apply hOutside i j hj q
    by_cases hq1:q∈colPatch i
    · exact Or.inr (fun hq2=>hq (Finset.mem_filter.mpr ⟨hq1,hq2⟩))
    · exact Or.inl hq1
  have hIn (j:R)(hj:j∈rowPatch i)(q:Col)(hq:q∈P):
      |((actualFirstSelectedRowMatrix432 (Win) A)-flat i) j q|≤δ:=
    hDiff i j hj q (Finset.mem_filter.mp hq).1
  have hE:=actualOldFiniteLocalPerturbedRows432
    (actualFirstSelectedRowMatrix432 (Win) A) (flat i) (rowPatch i) P
    v Krow Kcol δ hδ (hrow i) hP hOut hIn
  have hEq:(∑q∈P,(v q)^2)=∑q∈colPatch i,if q∈(Win).active then (v q)^2 else 0:=by
    unfold P
    rw [Finset.sum_filter]
  rw [hEq] at hE
  exact (hFlat v i hi).trans ((mul_le_mul_of_nonneg_left hE hC).trans_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSelectedLocalPerturbationDecision432
