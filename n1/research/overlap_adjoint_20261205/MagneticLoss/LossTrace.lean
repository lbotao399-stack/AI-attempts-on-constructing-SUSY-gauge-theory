import LossFrame

/-!
# Positive traces on both regions and exact cost of a discarded family
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
def sumProbe (f : ι → Fields n) (g : κ → Fields n) : State n →L[ℝ] ℝ :=
  ∑ i, ∑ j, pairProbe (f i) (g j)

theorem sumProbe.eval (a : State n) (f : ι → Fields n) (g : κ → Fields n) :
    sumProbe f g a = ∑ i, ∑ j, response (plusKet n) a (f i) (g j) := by
  simp only [sumProbe,ContinuousLinearMap.sum_apply]
  rfl

theorem sumProbe.swap (a : State n) (f : ι → Fields n) (g : κ → Fields n) :
    sumProbe f g a = sumProbe g f a := by
  rw [eval,eval,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => response_swap _ _ _ _

theorem sumProbe.nonneg (p : pairCone a) (h : plusFamily f) (q : plusFamily g) :
    0 ≤ sumProbe f g a := by
  rw [eval]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => p _ _ (h i) (q j)

theorem response_erase (p : pairCone a) (h : u ∈ physicalPlus n) (k : v ∈ physicalPlus n)
    (x : Fields n) (q : x = u ∨ x = 0) :
    response (plusKet n) a x v ≤ response (plusKet n) a u v := by
  rcases q with rfl|rfl
  · exact le_rfl
  have t := response_line (plusKet n) a u v 0 0
  simp only [zero_smul,add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul] at t
  exact t.le.trans (p _ _ h k)

theorem sumProbe.erase (p : pairCone a) (h : plusFamily f) (q : plusFamily g)
    (x : ι → Fields n) (t : ∀ i, x i = f i ∨ x i = 0) :
    sumProbe x g a ≤ sumProbe f g a := by
  rw [eval,eval]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => response_erase p (h i) (q j) _ (t i)

theorem sumProbe.complete [DecidableEq ι] (M : Matrix τ ι ℂ) (N : Matrix ι ι ℂ) (r : ℝ)
    (p : (r:ℂ) • (1 : Matrix ι ι ℂ) = Mᴴ*M+Nᴴ*N) (f : ι → Fields n)
    (g : κ → Fields n) (a : State n) :
    sumProbe (mixColumns M f) g a + sumProbe (mixColumns N f) g a = r * sumProbe f g a := by
  simp only [eval]
  conv_lhs => lhs; rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.re (complete_reading (plusKet n) (createPair (g j) a) M N r p f)
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.re_sum] at h
  exact h

variable {A : Matrix (Slot m) (Slot n) ℂ} {r d : ℝ}

theorem sumProbe.le (p : pairCone a) (h : rowEstimate A d r)
    {f : Slot n → Fields n} (q : plusFamily f) (t : plusFamily g) :
    sumProbe (mixColumns A f) g a ≤ r * sumProbe f g a := by
  obtain ⟨B,e⟩ := h.complete
  exact le_trans (le_add_of_nonneg_right (nonneg p (q.mix B) t)) (complete _ _ _ e _ _ _).le

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.sumProbe.eval
#print axioms XuGap.MagneticGrid.Centered.sumProbe.swap
#print axioms XuGap.MagneticGrid.Centered.sumProbe.nonneg
#print axioms XuGap.MagneticGrid.Centered.response_erase
#print axioms XuGap.MagneticGrid.Centered.sumProbe.erase
#print axioms XuGap.MagneticGrid.Centered.sumProbe.complete
#print axioms XuGap.MagneticGrid.Centered.sumProbe.le

/-!
# Restricting the full contraction to a region and all of its microscopic descendants
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {A : Matrix (Slot m) (Slot n) ℂ} {r d : ℝ}
open scoped Classical
def regionSlots (F : Set (Site n)) (i : Slot n) :=
  if i.1 ∈ F ∧ i.2.1 < 2 then basisMode i else (0 : Fields n)

def coversRegion (F : Set (Site n)) (H : Set (Site m)) (d : ℝ) :=
  ∀ x ∈ H, ∀ y, reaches d x y → y ∈ F

theorem plus_region (F : Set (Site n)) : plusFamily (regionSlots F) := by
  intro i
  unfold regionSlots
  split_ifs with h
  · exact unit_plus_slot i h.2
  exact (physicalPlus n).zero_mem

theorem slot_column (A : Matrix (Slot m) (Slot n) ℂ) (i : Slot m) (j : Slot n) :
    flatten n (asColumn Aᴴ (basisMode i)) j = conj (A i j) := by
  change flatten n (actColumn Aᴴ ((flatten m).symm (Pi.single i 1))) j = _
  rw [actColumn,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,mulVec_single_one]
  rfl

theorem region_column {F : Set (Site n)} {H : Set (Site m)} (c : coversRegion F H d)
    (r : inRange A d) (i : Slot m) :
    asColumn Aᴴ (regionSlots H i) = mixColumns A (regionSlots F) i ∨
    asColumn Aᴴ (regionSlots H i) = 0 := by
  rw [regionSlots]
  split_ifs with h
  · left
    apply (flatten n).injective
    funext j
    rw [slot_column,mixColumns,map_sum,Finset.sum_apply,sum_eq_single j]
    · by_cases u : A i j = 0
      · simp [u]
      obtain ⟨b,t⟩ := r i j u
      rw [regionSlots,if_pos ⟨c _ h.1 _ b,t h.2⟩,map_smul]
      change _ = conj (A i j) * (Pi.single j (1:ℂ) : Slot n → ℂ) j
      simp
    · intro k _ hk
      rw [regionSlots]
      split_ifs
      · rw [map_smul]
        change conj (A i k) * (Pi.single k (1:ℂ) : Slot n → ℂ) j = 0
        rw [Pi.single_eq_of_ne (Ne.symm hk),mul_zero]
      simp
    · simp
  right; exact map_zero _

def taken (A : Matrix (Slot m) (Slot n) ℂ) (H : Set (Site m)) :=
  fun i => asColumn Aᴴ (regionSlots H i)

theorem inRange.taken_plus (a : inRange A d) (H : Set (Site m)) : plusFamily (taken A H) :=
  fun i => a.plus (plus_region H i)

theorem rowEstimate.area {F : Set (Site n)} {H : Set (Site m)}
    (a : rowEstimate A d r) (c : coversRegion F H d) {ι : Type} [Fintype ι]
    {g : ι → Fields n} {X : State n} (p : pairCone X) (b : plusFamily g) :
    sumProbe (taken A H) g X ≤ r * sumProbe (regionSlots F) g X :=
  (sumProbe.erase p ((plus_region F).mix A) b _ (region_column c a.reach)).trans
    (sumProbe.le p a (plus_region F) b)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.plus_region
#print axioms XuGap.MagneticGrid.Centered.slot_column
#print axioms XuGap.MagneticGrid.Centered.region_column
#print axioms XuGap.MagneticGrid.Centered.inRange.taken_plus
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.area
