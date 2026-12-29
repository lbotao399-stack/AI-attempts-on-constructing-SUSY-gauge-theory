import LossTrace

/-!
# Keeping both the discarded rows and the full positive complement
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
theorem response_at_zero (a : State n) (x : Fields n) :
    response (plusKet n) a 0 x = 0 := by
  simpa using response_line (plusKet n) a x x 0 0

theorem sumProbe.keep {p q : ι → Fields n} (s : ∀ i, q i = p i ∨ q i = 0)
    (g : κ → Fields n) (a : State n) :
    sumProbe q g a + sumProbe (p-q) g a = sumProbe p g a := by
  simp only [eval,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply]
  rcases s i with e|e <;> simp [e,response_at_zero]

theorem sumProbe.union (f : ι → Fields n) (p : τ → Fields n) (g : κ → Fields n)
    (a : State n) : sumProbe (Sum.elim f p) g a = sumProbe f g a + sumProbe p g a := by
  simp only [eval,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

omit [Fintype ι] in
theorem plusFamily.sub (h : plusFamily f) {p : ι → Fields n} (q : plusFamily p) :
    plusFamily (f-p) :=
  fun i => (physicalPlus n).sub_mem (h i) (q i)

variable {A : Matrix (Slot m) (Slot n) ℂ} {r d : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}

theorem rowEstimate.hole (w : rowEstimate A d r) (t : coversRegion F H d) :
    ∃ D : Slot m ⊕ Slot n → Fields n, plusFamily D ∧
    ∀ {ι : Type} [Fintype ι] (g : ι → Fields n) (a : State n),
      sumProbe (taken A H) g a + sumProbe D g a = r * sumProbe (regionSlots F) g a := by
  obtain ⟨B,h⟩ := w.complete
  let T := taken A H
  let U := mixColumns A (regionSlots F)
  let D := mixColumns B (regionSlots F)
  refine ⟨Sum.elim (U-T) D,?_,?_⟩
  · rintro (i|j)
    · exact (((plus_region F).mix A).sub (w.reach.taken_plus H)) i
    exact ((plus_region F).mix B) j
  intro ι _ g a
  have s : ∀ i, T i = U i ∨ T i = 0 := region_column t w.reach
  rw [sumProbe.union,←add_assoc,sumProbe.keep s]
  exact sumProbe.complete _ _ _ h _ _ _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.response_at_zero
#print axioms XuGap.MagneticGrid.Centered.sumProbe.keep
#print axioms XuGap.MagneticGrid.Centered.sumProbe.union
#print axioms XuGap.MagneticGrid.Centered.plusFamily.sub
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.hole

/-!
# One positive square for each of the two cuts and a nonnegative common remainder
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
variable {A T B : Matrix (Slot m) (Slot n) ℂ} {r d e : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)} {a : State n}
def areaProbe (F G : Set (Site n)) := sumProbe (regionSlots F) (regionSlots G)

def retained (A : Matrix (Slot m) (Slot n) ℂ) (H J : Set (Site m)) :=
  sumProbe (taken A H) (taken A J)

def oneLoss (r : ℝ) (A : Matrix (Slot m) (Slot n) ℂ)
    (F : Set (Site n)) (H J : Set (Site m)) (a : State n) :=
  r * sumProbe (regionSlots F) (taken A J) a - retained A H J a

theorem retained.swap (A : Matrix (Slot m) (Slot n) ℂ)
    (H J : Set (Site m)) (a : State n) : retained A H J a = retained A J H a :=
  sumProbe.swap a _ _

theorem oneLoss.nonneg (w : rowEstimate A d r) (c : coversRegion F H d)
    (p : pairCone a) (J : Set (Site m)) : 0 ≤ oneLoss r A F H J a :=
  sub_nonneg.mpr (w.area c p (w.reach.taken_plus J))

theorem rowEstimate.squares (h : rowEstimate A d r) (u : coversRegion F H d)
    (v : coversRegion G J d) :
    ∃ D E : Slot m ⊕ Slot n → Fields n, plusFamily D ∧ plusFamily E ∧
    ∀ a : State n, oneLoss r A F H J a = sumProbe D (taken A J) a ∧
      oneLoss r A G J H a = sumProbe E (taken A H) a ∧
      r^2 * areaProbe F G a = retained A H J a + oneLoss r A F H J a +
        oneLoss r A G J H a + sumProbe D E a := by
  obtain ⟨D,b,d₀⟩ := h.hole u
  obtain ⟨E,c,e₀⟩ := h.hole v
  refine ⟨D,E,b,c,fun a => ?_⟩
  have l : oneLoss r A F H J a = sumProbe D (taken A J) a :=
    sub_eq_of_eq_add' (d₀ (taken A J) a).symm
  have j : oneLoss r A G J H a = sumProbe E (taken A H) a :=
    sub_eq_of_eq_add' (e₀ (taken A H) a).symm
  refine ⟨l,j,?_⟩
  have t := e₀ (regionSlots F) a
  rw [sumProbe.swap a _ (regionSlots F),sumProbe.swap a E (regionSlots F),
    sumProbe.swap a (regionSlots G) (regionSlots F)] at t
  rw [areaProbe,sq,mul_assoc,←t,mul_add,←d₀,←d₀,l,j,sumProbe.swap a (taken A H) E,retained]
  abel

theorem rowEstimate.keepSingles (h : rowEstimate A d r) (u : coversRegion F H d)
    (v : coversRegion G J d) (p : pairCone a) :
    retained A H J a + oneLoss r A F H J a + oneLoss r A G J H a ≤
      r^2 * areaProbe F G a := by
  obtain ⟨D,E,b,c,f⟩ := h.squares u v
  rw [(f a).2.2]
  exact le_add_of_nonneg_right (sumProbe.nonneg p b c)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.retained.swap
#print axioms XuGap.MagneticGrid.Centered.oneLoss.nonneg
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.squares
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.keepSingles

/-!
# A probe changing just one of the four columns tests the deficit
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
variable {A T B : Matrix (Slot m) (Slot n) ℂ} {r d e : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)} {a : State n}
def linearChange (A T : Matrix (Slot m) (Slot n) ℂ) (H J : Set (Site m)) (a : State n) :=
  sumProbe (taken T H) (taken A J) a - retained A H J a -
    sumProbe (taken T H - taken A H) (taken A J) a

theorem linearChange.le (z : rowEstimate A d r) (t : rowEstimate T e r)
    (u : coversRegion F H e) (p : pairCone a) (J : Set (Site m)) :
    linearChange A T H J a ≤ oneLoss r A F H J a := by
  unfold linearChange oneLoss
  refine le_trans (sub_le_self _ (sumProbe.nonneg p
    ((t.reach.taken_plus H).sub (z.reach.taken_plus H)) (z.reach.taken_plus J))) ?_
  exact sub_le_sub (t.area u p (z.reach.taken_plus J)) le_rfl

theorem two_tests (z : rowEstimate A d r) (t : rowEstimate T e r)
    (w : rowEstimate B e r) (u : coversRegion F H d) (v : coversRegion G J d)
    (u' : coversRegion F H e) (v' : coversRegion G J e) (p : pairCone a) :
    retained A H J a + linearChange A T H J a + linearChange A B J H a ≤
      r^2 * areaProbe F G a :=
  (add_le_add (add_le_add le_rfl (linearChange.le z t u' p J))
    (linearChange.le z w v' p H)).trans (z.keepSingles u v p)

theorem response_change_one (a : State n) (x y z : Fields n) :
    response (plusKet n) a y z - response (plusKet n) a x z -
    response (plusKet n) a (y-x) z =
      (splitRead (plusKet n) a (y-x) x z z).re + (splitRead (plusKet n) a x (y-x) z z).re := by
  have l (u : Fields n) :
      response (plusKet n) a u z = (splitRead (plusKet n) a u u z z).re := rfl
  rw [l,l,l]
  conv_lhs => lhs; lhs; rw [show y = (y-x)+x by abel]
  simp only [splitRead,between,partner_add,insert_add,map_add,inner_add_right,Complex.add_re]
  ring

theorem linearChange.read (A T : Matrix (Slot m) (Slot n) ℂ) (H J : Set (Site m)) (a : State n) :
    linearChange A T H J a =
      ∑ i, ∑ j, let x := taken A H i
                let y := taken T H i
                let z := taken A J j
                (splitRead (plusKet n) a (y-x) x z z).re + (splitRead (plusKet n) a x (y-x) z z).re := by
  simp only [linearChange,retained,sumProbe.eval,←Finset.sum_sub_distrib,Pi.sub_apply,
    response_change_one]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.linearChange.le
#print axioms XuGap.MagneticGrid.Centered.two_tests
#print axioms XuGap.MagneticGrid.Centered.response_change_one
#print axioms XuGap.MagneticGrid.Centered.linearChange.read
