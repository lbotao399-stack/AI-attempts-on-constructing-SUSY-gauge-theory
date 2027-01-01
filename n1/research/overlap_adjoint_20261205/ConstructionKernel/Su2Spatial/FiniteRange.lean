import Su2Spatial.Rows

/-! At a fixed thermal period the coefficient is allowed to see the entire circle. Time lifts of a finite ordered list fit inside some finite four-dimensional support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem localTest.scalar (hc : cylinder b c) (hb : boundedBorel c) :
    localTest b (fun r U => c r U • (1 : Bra r.slots)) :=
  localTest.word c (fun i : Fin 0 => Fin.elim0 i) hc hb (fun i => Fin.elim0 i)

theorem list_support (x : Fin k → CoverSlot) : ∃ d, ∀ i, inCell d (x i).1 := by
  let D := fun i => ∑ j, ((x i).1 j).natAbs
  refine ⟨∑ i, D i,?_⟩
  intro i j
  have h1 : ((x i).1 j).natAbs ≤ D i :=
    Finset.single_le_sum (f:=fun l => ((x i).1 l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : D i ≤ ∑ i, D i := Finset.single_le_sum (f:=D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa using Int.ofNat_le.mpr (h1.trans h2)

theorem localTest.polynomial (h : localTest b P) (p : ℕ) :
    ∃ d, localTest d (fun r => dressSource r (partialOverlap p) (P r)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,dressed_zero]
    exact ⟨0,localTest.zero⟩
  | add _ _ hf hg =>
    obtain ⟨d,hf⟩ := hf
    obtain ⟨a,hg⟩ := hg
    simp only [Pi.add_apply,dressed_add]
    exact ⟨max d a,(hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))⟩
  | word c x hc hb _ =>
    obtain ⟨d,hd⟩ := list_support x
    have hg := ((cellTest.word (fun _ _ => 1) x (cellCylinder.constant _)
      (boundedBorel.const _) hd).polynomial p).spatial
    refine ⟨max b (d+(1+2*p)),?_⟩
    convert ((localTest.scalar hc hb).mono (le_max_left _ _)).mul
      (hg.mono (le_max_right _ _)) using 1
    funext r U
    simp only [dressSource,insertion,localWord,Pi.mul_apply,map_smul,one_smul,smul_mul_assoc,one_mul]

theorem localTest.degree (h : localTest b P) :
    ∃ d : ℕ, ∀ D ≥ d, ∀ s : FixedRegulator, degreeAtMost s D (P s) := by
  induction h with
  | zero =>
    refine ⟨0,?_⟩
    intro D _ s U _
    simp [cutSource]
  | @word k c x _ _ _ =>
    exact ⟨k,fun _ hd _ => word_degree _ _ hd⟩
  | add _ _ hf hg =>
    obtain ⟨d,hf⟩ := hf
    obtain ⟨a,hg⟩ := hg
    refine ⟨max d a,?_⟩
    intro D hD s U hu
    have h₁ := hf D (le_of_max_le_left hD) s U hu
    have h₂ := hg D (le_of_max_le_right hD) s U hu
    simp only [cutSource,Pi.add_apply,map_add] at *
    rw [h₁,h₂]

end Thermal.Su2Construction
end
