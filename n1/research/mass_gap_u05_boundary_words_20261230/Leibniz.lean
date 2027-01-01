import BoundaryWords.ReadSize

/-! An exact forward difference of an ordered product is a sum of single-factor differences with the suffix advanced. This calculation uses no graded exchange. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}

def suffixDiff (D : Notes tr) (i : ℕ) (μ : Fin 4) (A B : SeriesWord) :=
  readingAt D i μ (A ++ progressed B) - readingAt D i μ (A ++ B)

theorem suffix_step (h : Conventions D) (i : ℕ) (μ : Fin 4) (A B : SeriesWord) (u : ShiftedMark) :
    suffixDiff D i μ A (u::B) =
      readingAt D i μ (A ++ differ u :: progressed B) + suffixDiff D i μ (A ++ [u]) B := by
  funext N j
  let v := PairedWords.delta tr μ N
  have t := reading_sub h i N u.base.1 (sampled v (j+1) u).2 (sampled v j u).2
    (shifted v j A) (shifted v j (progressed B))
  simp only [suffixDiff,readingAt,Pi.sub_apply,Pi.add_apply,List.append_assoc,
    List.singleton_append,show progressed (u::B) = advanceMark u :: progressed B from rfl,
    shifted,List.map_append,List.map_cons,sample_sub,sampled_step]
  simp only [shifted,sampled,v] at t
  simp only [sampled]
  rw [t]
  abel

theorem suffix_gain (h : Conventions D) (i : ℕ) (μ : Fin 4) (b k : ℕ) (K : Label → ℕ)
    (step : ∀ L : SeriesWord, Gain tr (b + costOf K L) (depth L + k) (iterDiff k (readingAt D i μ L)))
    (A B : SeriesWord) :
    Gain tr (b + costOf K (A ++ B)) (depth (A ++ B) + (k+1))
      (iterDiff k (suffixDiff D i μ A B)) := by
  induction B generalizing A with
  | nil =>
    rw [suffixDiff,show progressed [] = [] from rfl,sub_self]
    exact iter_nil _ _ _ _
  | cons u B ih =>
    rw [suffix_step h,iter_add]
    apply Gain.add
    · have e := step (A ++ differ u :: progressed B)
      rwa [cost_step,depth_step,add_assoc,add_comm 1 k] at e
    · have e := ih (A ++ [u])
      rwa [List.append_assoc,List.singleton_append] at e

theorem all_gains (h : Conventions D) (p : WordSize D i μ K b) (k : ℕ) (L : SeriesWord) :
    Gain tr (b + costOf K L) (depth L + k) (iterDiff k (readingAt D i μ L)) := by
  induction k generalizing L with
  | zero => exact p L
  | succ k ih =>
    rw [iterDiff,shift_identity]
    exact suffix_gain h i μ b k K ih [] L

#print axioms BoundaryWords.suffixDiff
#print axioms BoundaryWords.suffix_step
#print axioms BoundaryWords.suffix_gain
#print axioms BoundaryWords.all_gains

end BoundaryWords
end
