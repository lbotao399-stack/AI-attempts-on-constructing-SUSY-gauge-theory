import ChargeLimit.FluxAction
import ChargeLimit.FluxCoordinates

/-! From the single-label Ward calculus on word representatives to
the four positive tests at arbitrary positive time. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

namespace Action
variable (q : Action D)

def readings (x : D) : Local D where
  left i := q.left i x
  right j := q.right j x
  lr i j := q.left i (q.right j x)
  rl i j := q.right j (q.left i x)

def components (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D) (μ : Fin 4) :=
  G x (S t 0 (q.lower μ x))

def Mates (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) : Prop :=
  ∀ i x y, G x (S t 0 (q.left i y)) = G (q.right i x) (S t 0 y)

lemma Mates.swap {q : Action D} (h : q.Mates G S t) (w : ShiftLaw G S) (hg : Gram G)
    (ht : 0 < t) (i : Fin 2) (x y : D) :
    G x (S t 0 (q.right i y)) = G (q.left i x) (S t 0 y) := by
  rw [w.swapped hg ht,neg_zero,← h i y x,w.swapped hg ht 0 (q.left i x),neg_zero,star_star]

lemma mixed (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t) {x : D}
    (b : q.Built x) (a : Coordinates G S t x (q.components G S t x)) (i j : Fin 2) :
    G x (S t 0 ((q.readings x).lr i j)) + G x (S t 0 ((q.readings x).rl i j)) =
      target (raise (q.components G S t x)) i j := by
  have he : G x (S t 0 (q.anti i j x)) =
      G x (S t 0 ((q.readings x).lr i j)) + G x (S t 0 ((q.readings x).rl i j)) := by
    simp only [anti,LinearMap.add_apply,Module.End.mul_apply,← w.translated_apply ht,
      map_add,readings]
  rw [← he,b.close]
  unfold translation target Spectral.weight
  rw [← w.translated_apply ht,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,w.translated_apply,a.lower w hg ht]
  rfl

lemma exact_reading (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t) {x : D}
    (b : q.Built x) (m : q.Mates G S t) (a : Coordinates G S t x (q.components G S t x)) :
    Reading G S t x (raise (q.components G S t x)) 1 (fun _ => q.readings x) where
  scale := one_pos
  jl i j := by
    simp only [readings,m i,sub_self]
    exact tendsto_const_nhds
  jr i j := by
    simp only [readings,m.swap w hg ht,sub_self]
    exact tendsto_const_nhds
  mixed i j := by
    simp only [q.mixed w hg ht b a i j,ofReal_one,one_mul]
    exact tendsto_const_nhds

end Action
end Flux
end ChargeLimit.Heat
