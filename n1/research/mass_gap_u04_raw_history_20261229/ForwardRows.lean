import XuGap.ForwardSpin

/-!
# Finite strings of Borel row substitutions

The stages may have different ranks and may depend on one common record.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {Ω : Type} [MeasurableSpace Ω] {a m n : ℕ}

structure Transport (B : Ω → Block m n) : Prop where
  limited : ∀ i j, Limited (fun w => B w i j)
  inter : ∀ w, chir * B w = B w * chir
  mate : ∀ w u, partner (u ᵥ* B w) = partner u ᵥ* B w

theorem from_stencil {B : Ω → Stencil m n} (hb : ∀ i j, Limited (fun w => (B w i j : ℂ))) :
    Transport (fun w => spinBlind (B w)) := by
  refine ⟨?_,fun w => spin_intertwines (B w) gradingSpin,fun w => spin_partner (B w)⟩
  intro i j
  by_cases h : i.2.1 = j.2.1
  · simp only [spinBlind,h,if_true]
    exact hb _ _
  · simp only [spinBlind,h,if_false]
    exact limited_const _

theorem transport_identity (n : ℕ) : Transport (fun _ : Ω => (1 : Op n)) := by
  refine ⟨fun _ _ => limited_const _,?_,?_⟩
  · intro w
    rw [Matrix.mul_one,Matrix.one_mul]
  · intro w u
    rw [Matrix.vecMul_one,Matrix.vecMul_one]

variable {A : Ω → Block a m} {B : Ω → Block m n}

theorem Transport.chain (hA : Transport A) (hB : Transport B) :
    Transport (fun w => A w * B w) := by
  refine ⟨fun i j => ?_,fun w => ?_,fun w u => ?_⟩
  · simp only [Matrix.mul_apply]
    exact limited_sum _ _ fun k => (hA.limited i k).times (hB.limited k j)
  · rw [← Matrix.mul_assoc,hA.inter,Matrix.mul_assoc,hB.inter,Matrix.mul_assoc]
  · rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,hB.mate,hA.mate]

def Transport.pull (hB : Transport B) (x : Ω → Line m) (w : Ω) : Line n where
  row := (x w).row ᵥ* B w
  sign := (x w).sign
  square := (x w).square
  real := (x w).real
  chiral := by
    rw [Matrix.vecMul_vecMul,← hB.inter,← Matrix.vecMul_vecMul,(x w).chiral,Matrix.vecMul_smul]

theorem Transport.regular (hB : Transport B) {x : Ω → Line m} (hx : RegularLine x) :
    RegularLine (hB.pull x) := by
  refine ⟨fun i => ?_,hx.2⟩
  simp only [Transport.pull,Matrix.vecMul,dotProduct]
  exact limited_sum _ _ fun j => (hx.1 j).times (hB.limited j i)

theorem Transport.endpoint (hB : Transport B) (x : Line m) :
    RegularLine (hB.pull (fun _ => x)) :=
  hB.regular ⟨fun _ => limited_const _,limited_const _⟩

theorem Transport.pull_mate (hB : Transport B) (x : Ω → Line m) (w : Ω) :
    partner (hB.pull x w).row = partner (x w).row ᵥ* B w := hB.mate w _

#print axioms XuGap.Forward.Transport
#print axioms XuGap.Forward.from_stencil
#print axioms XuGap.Forward.transport_identity
#print axioms XuGap.Forward.Transport.chain
#print axioms XuGap.Forward.Transport.pull
#print axioms XuGap.Forward.Transport.regular
#print axioms XuGap.Forward.Transport.endpoint
#print axioms XuGap.Forward.Transport.pull_mate

end XuGap.Forward
