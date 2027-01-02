import Su2Joint.Transfer

/-! Closure of the full coefficient algebra under a gauge-dependent Gaussian map. The spin and source-tag factors may have different finite index types. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J : Type}

def separateRows (I J : Type) := (spin I J).prod (tags I J)

theorem separate_combine (x : Test I × Test J) :
    separateRows I J (combine I J x) = x := rfl

theorem split_map (A : Test I →ₗ[ℂ] Split l J) (p : Bra I) :
    ExteriorAlgebra.map (separateRows (Slot l) J)
      (ExteriorAlgebra.map ((combine (Slot l) J).comp A) p) =
        ExteriorAlgebra.map A p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι u => simp only [ExteriorAlgebra.map_apply_ι,LinearMap.comp_apply,separate_combine]
  | mul _ _ ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]

variable [Fintype J]

theorem observable_gaussian (A : Config n → Test I →ₗ[ℂ] Split l J)
    (h : ∀ u, Continuous (fun U => A U u)) {P : Config n → Bra I} (hp : Observable n I P) :
    Observable n J (fun U => gaussianMap (A U) (P U)) := by
  apply hp.linear
  intro p
  have ha : ∀ u i, Bounded n (fun U => ((combine (Slot l) J).comp (A U)) u i) := by
    intro u i
    cases i with
    | inl i => exact bounded_continuous ((continuous_apply i).comp (h u).fst)
    | inr i => exact bounded_continuous ((continuous_apply i).comp (h u).snd)
  have ho := observable_map (fun U => (combine (Slot l) J).comp (A U)) ha p
  have he := ho.linear (fun _ => (expectation l J).comp
    (ExteriorAlgebra.map (separateRows (Slot l) J)).toLinearMap) (fun _ => .const _)
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,split_map] at he
  exact he

theorem spread_continuous (n : ℕ) : Continuous (spread (n:=n)) := by
  have hp : Continuous (projection (n:=n)) :=
    (average_continuous n).matrix_transpose.matrix_mul (average_continuous n)
  exact (continuous_const.smul (continuous_const.sub hp)).add (continuous_const.smul hp)

theorem reverse_continuous (u : Test (Slot (n*3))) :
    Continuous (fun U => reverseRows (n:=n) U u) :=
  (continuous_const.matrix_vecMul (spread_continuous n)).prodMk
    (continuous_const.matrix_vecMul (mean_continuous n).matrix_transpose)

omit [Fintype J] in
theorem reverse_tag_continuous (u : Test (Slot (n*3) ⊕ J)) :
    Continuous (fun U => reverseTagged (n:=n) U J u) := by
  apply Continuous.prodMk (continuous_const.matrix_vecMul (spread_continuous n))
  refine continuous_pi fun j => ?_
  cases j with
  | inr i => exact continuous_const
  | inl i =>
    exact (continuous_apply i).comp
      ((continuous_const (y:=spin (Slot (n*3)) J u)).matrix_vecMul
        (mean_continuous n).matrix_transpose)

theorem conditional_observable {P : Config (n*3) → Bra (Slot (n*3))}
    (h : Observable (n*3) (Slot (n*3)) P) :
    Observable (n*3) (Slot n) (fun U => conditional U (P U)) :=
  observable_gaussian reverseRows reverse_continuous h

theorem tagged_observable {P : Config (n*3) → Bra (Slot (n*3) ⊕ J)}
    (h : Observable (n*3) (Slot (n*3) ⊕ J) P) :
    Observable (n*3) (Slot n ⊕ J) (fun U => tagged U J (P U)) :=
  observable_gaussian (fun U => reverseTagged U J) reverse_tag_continuous h

end XuGap.Su2Construction.Joint
end
