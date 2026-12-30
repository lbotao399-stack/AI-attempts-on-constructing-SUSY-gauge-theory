import Recovered.Word
import XuGap.ActualStationaryGeneratedRoster948

/-! Group by transported physical marks before any evaluation. Repetitions remain visible. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Slot Op)
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryCountableMarkedEval948
variable {n k : ℕ} [NeZero n] {A : Config n} {X M L R W : Type}
variable {F : Family X M L k} {G : Family X W R k}
variable {z : M → LoopSlot n} {w : W → LoopSlot n}

def symbols (F : Family X M L k) (z : M → LoopSlot n) (i j : X) (l : L) :
    Multiset (LoopSlot n) := ↑((F.marks i j l).map z)

def coefficient (F : Family X M L k) (z : M → LoopSlot n) (i j : X)
    (B : Multiset (LoopSlot n)) : ℂ :=
  ∑' l : (symbols F z i j ⁻¹' {B}), F.coefficient i j l

def matchesAt (F : Family X M L k) (z : M → LoopSlot n)
    (G : Family X W R k) (w : W → LoopSlot n) : Prop :=
  ∀ i j B, coefficient F z i j B = coefficient G w i j B

def monomial (A : Config n) (B : Multiset (LoopSlot n)) : ℂ :=
  (B.map (LoopSlot.read A)).prod

theorem word_value (z : M → LoopSlot n) (l : List M) :
    (l.map (sample A z)).prod = monomial A (↑(l.map z)) := by
  rw [monomial,Multiset.map_coe,Multiset.prod_coe,List.map_map]
  rfl

theorem coefficient_read (h : F.absRead (sample A z)) (i j : X) :
    HasSum (fun B => coefficient F z i j B * monomial A B) (F.read (sample A z) i j) := by
  have a := ((h i j).of_norm.hasSum.tsum_fiberwise (symbols F z i j))
  have t (B : Multiset (LoopSlot n)) :
      (∑' l : (symbols F z i j ⁻¹' {B}),
        eval (sample A z) (F.coefficient i j l) (F.marks i j l)) =
      coefficient F z i j B * monomial A B := by
    rw [coefficient,← tsum_mul_right]
    apply tsum_congr
    intro l
    have e : symbols F z i j l = B := l.2
    rw [eval,word_value]
    exact congrArg (fun U => F.coefficient i j l * monomial A U) e
  simp_rw [t] at a
  exact a

theorem same_read (v : matchesAt F z G w) (h : F.absRead (sample A z))
    (g : G.absRead (sample A w)) :
    F.read (sample A z) = G.read (sample A w) := by
  ext i j
  have f := coefficient_read h i j
  simp_rw [v i j] at f
  exact f.unique (coefficient_read g i j)

#print axioms XuGap.MagneticGrid.Recovered.symbols
#print axioms XuGap.MagneticGrid.Recovered.coefficient
#print axioms XuGap.MagneticGrid.Recovered.matchesAt
#print axioms XuGap.MagneticGrid.Recovered.monomial
#print axioms XuGap.MagneticGrid.Recovered.word_value
#print axioms XuGap.MagneticGrid.Recovered.coefficient_read
#print axioms XuGap.MagneticGrid.Recovered.same_read

end XuGap.MagneticGrid.Recovered
end
