import XuGap.Sprint01BareProfile

/-!
# Aggregating the separated first equation in both chiralities

The marked active letter has the same chirality as the probe.
The unmarked chi row has the other chirality. The remaining term
is the undivided physical vacuum times the distant overlap row.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

def sameBlock (w : Slot n) (z : Test (Slot n)) : Test (Slot n) :=
  fun i => if signAt i = signAt w then z i else 0

theorem sameBlockMarked (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (hu : gaugeDensity r.beta U ≠ 0) (hν : (4:ℤ) ∣ indexValue r U)
    (w : r.slots) (z : Test r.slots) :
    let X := slotX r.geometry.n
    let V := sourceKet r U true
    let L := fockForm (reference r.geometry.n)
    L (X (unitRow w) (X (sameBlock w z) V)) = L (X (unitRow w) (X z V)) := by
  dsimp only
  rw [← coordinateSum _ (sameBlock w z), ← coordinateSum _ z]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  by_cases e : signAt i = signAt w
  · rw [sameBlock, if_pos e]
  rw [sameBlock, if_neg e, zero_mul]
  have hw : signAt w = 1 ∨ signAt w = -1 := by unfold signAt; split <;> simp
  have hi : signAt i = 1 ∨ signAt i = -1 := by unfold signAt; split <;> simp
  have hm := markedVanish r U hu hν [w,i] (by
    simp only [degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega)
  exact (mul_eq_zero_of_right (z i) hm).symm

structure FirstRow (r : XuGap.ActualU1FiniteRegulator) where
  w : r.slots
  f : r.gaugeConfig → Test r.slots
  coeff : r.gaugeConfig → ℂ
  index : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U

namespace FirstRow
variable {r : XuGap.ActualU1FiniteRegulator} (b : FirstRow r)

def g (U : r.gaugeConfig) :=
  b.f U ᵥ* (if signAt b.w = -1 then posChir r.geometry.n else negChir r.geometry.n)

def weight (U : r.gaugeConfig) := (gaugeDensity r.beta U:ℂ) * b.coeff U

def marked (U : r.gaugeConfig) :=
  let X := slotX r.geometry.n
  b.weight U * (2 * fockForm (reference r.geometry.n)
    (X (unitRow b.w) (X (sameBlock b.w (b.g U ᵥ* overlap U)) (sourceKet r U true))))

def chi (U : r.gaugeConfig) :=
  let X := slotX r.geometry.n
  b.weight U * fockForm (reference r.geometry.n) (X (unitRow b.w) (X (b.g U) (original U)))

def far (U : r.gaugeConfig) :=
  b.weight U * (2 * ((b.g U ᵥ* ((1-overlap U)*charge)) ⬝ᵥ unitRow b.w) * vacuum U 0)

theorem pointwise (U : r.gaugeConfig) : b.marked U = -2*b.chi U + b.far U := by
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [marked, chi, far, weight, hu]
  have he := markedE1 r U hu (b.index U hu) (b.g U) (unitRow b.w)
  dsimp only [marked, chi, far]
  rw [sameBlockMarked r U hu (b.index U hu), he]
  rw [reference_bra r.geometry.even (original U), original_empty, masslessTuning]
  ring

def read (p : r.gaugeConfig → ℂ) := ∫ U, p U ∂linkMeasure r.geometry.n

structure FiniteReads : Prop where
  c : Integrable b.chi (linkMeasure r.geometry.n)
  remote : Integrable b.far (linkMeasure r.geometry.n)

theorem integrated (h : b.FiniteReads) :
    read (r := r) b.marked = -2*read (r := r) b.chi + read (r := r) b.far := by
  unfold read
  simp_rw [pointwise]
  rw [integral_add (h.c.const_mul _) h.remote, integral_const_mul]

end FirstRow
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.sameBlock
#print axioms XuGap.Sprint01.sameBlockMarked
#print axioms XuGap.Sprint01.FirstRow
#print axioms XuGap.Sprint01.FirstRow.g
#print axioms XuGap.Sprint01.FirstRow.weight
#print axioms XuGap.Sprint01.FirstRow.marked
#print axioms XuGap.Sprint01.FirstRow.chi
#print axioms XuGap.Sprint01.FirstRow.far
#print axioms XuGap.Sprint01.FirstRow.pointwise
#print axioms XuGap.Sprint01.FirstRow.read
#print axioms XuGap.Sprint01.FirstRow.FiniteReads
#print axioms XuGap.Sprint01.FirstRow.integrated
