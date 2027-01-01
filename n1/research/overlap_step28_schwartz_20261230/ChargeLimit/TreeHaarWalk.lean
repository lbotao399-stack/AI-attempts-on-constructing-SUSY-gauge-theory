import ChargeLimit.TreeHaarBranch

/-! Rooted transport is continuous and uses only the tree links. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

lemma walk_cont (x : Lattice N) (b : Bit) :
    Continuous (fun U : GaugeField (N*2) => Forest.walk U x b) := by
  by_cases hb : b = root
  · simp only [hb,Forest.walk_root]
    exact continuous_const
  have he (U : GaugeField (N*2)) :
      Forest.walk U x b = Forest.walk U x (lo b (top b hb)) *
        U (node x (lo b (top b hb)),top b hb) := by rw [Forest.walk,dif_neg hb]
  simp only [he]
  exact (walk_cont x (lo b (top b hb))).mul (continuous_apply _)
termination_by (Forest.active b).card
decreasing_by exact Forest.smaller hb

lemma lift_cont (N : ℕ+) :
    Continuous (fun U : GaugeField (N*2) => lift U) :=
  continuous_pi fun _ => walk_cont _ _

lemma lift_eq (h : ∀ p, U (branch N p) = W (branch N p)) : lift U = lift W := by
  refine Forest.unique (Forest.anchor U) ?_
  intro x b i hb
  obtain ⟨p,he⟩ := tree_mem x hb
  apply Eq.trans _ (Forest.fixed U x b i hb)
  change lift U (node x b) * W (node x b,i) * _ = lift U (node x b) * U (node x b,i) * _
  rw [← he,← h]

lemma reduced (U : GaugeField (N*2)) (e : Edge (N*2)) :
    reduce U e = lift U e.1 * U e * (lift U (e.1+unitStep e.2))⁻¹ := rfl

lemma reduce_cont (N : ℕ+) : Continuous (fun U : GaugeField (N*2) => reduce U) := by
  refine continuous_pi fun e => ?_
  simp only [reduced]
  exact ((((continuous_apply _).comp (lift_cont N)).mul (continuous_apply _)).mul
    ((continuous_apply _).comp (lift_cont N)).inv)

lemma fixed_iff : Fixed U ↔ ∀ p, U (branch N p) = 1 := by
  constructor
  · intro h p
    obtain ⟨x,b,i,hb,he⟩ := child p
    rw [he,h x _ _ hb]
  intro h x b i hb
  obtain ⟨p,he⟩ := tree_mem x hb
  rw [← he,h]

end ChargeLimit.TreeHaar
