import XuGap.MagneticSeams

/-!
# The binary cochain is closed and non-exact

Every parallel 12 section sees one centre sign. All five other
coordinate periods vanish. The boundary of every periodic binary
link field has zero period, including at side one.
-/

noncomputable section
namespace XuGap

variable {n : ℕ}

def sheetBit (x : BoxSite n) (i j : Fin 4) : ZMod 2 :=
  if ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ x i + 1 = 0 ∧ x j + 1 = 0 then 1 else 0

theorem sheetBit_face (x : BoxSite n) (i j : Fin 4) :
    magneticFace x i j = if sheetBit x i j = 1 then magneticCentre else 1 := by
  unfold magneticFace sheetBit
  split <;> simp

theorem sheetBit_across (x : BoxSite n) {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j) :
    sheetBit (nextSite x k) i j = sheetBit x i j := by
  simp [sheetBit, nextSite, Pi.single_apply, hi.symm, hj.symm]

theorem sheetBit_closed (x : BoxSite n) {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j)
    (hij : i ≠ j) :
    (sheetBit (nextSite x k) i j - sheetBit x i j) +
    (sheetBit (nextSite x i) j k - sheetBit x j k) +
    (sheetBit (nextSite x j) k i - sheetBit x k i) = 0 := by
  rw [sheetBit_across x hi hj, sheetBit_across x hij hi.symm, sheetBit_across x hj.symm hij.symm]
  simp

def sectionSite (x : BoxSite n) (i j : Fin 4) (s t : ZMod n) : BoxSite n :=
  Function.update (Function.update x i s) j t

theorem sectionSite_step (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) (s t : ZMod n) :
    nextSite (sectionSite x i j s t) i = sectionSite x i j (s+1) t := by
  funext k
  by_cases h₁ : k = i
  · subst k
    simp [sectionSite, nextSite, h]
  · simp [sectionSite, nextSite, Pi.single_apply, Function.update, h₁]

def bitBoundary (a : BoxEdge n → ZMod 2) (x : BoxSite n) (i j : Fin 4) : ZMod 2 :=
  a (x,i) + a (nextSite x i,j) - a (nextSite x j,i) - a (x,j)

variable [NeZero n]

def bitPeriod (B : BoxSite n → Fin 4 → Fin 4 → ZMod 2) (x : BoxSite n) (i j : Fin 4) :
    ZMod 2 := ∑ s : ZMod n, ∑ t : ZMod n, B (sectionSite x i j s t) i j

theorem sheetBit_period (x : BoxSite n) {i j : Fin 4} (h : i < j) :
    bitPeriod sheetBit x i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  have hj : j ≠ 0 := by omega
  by_cases hz : i = 0 ∧ j = 1
  · rcases hz with ⟨rfl,rfl⟩
    simp [bitPeriod, sheetBit, sectionSite, add_eq_zero_iff_eq_neg, ite_and]
  · simp [bitPeriod, sheetBit, hj, hz]

theorem bitBoundary_period (a : BoxEdge n → ZMod 2) (x : BoxSite n) {i j : Fin 4}
    (h : i ≠ j) : bitPeriod (bitBoundary a) x i j = 0 := by
  have h₁ (s t : ZMod n) :
      nextSite (sectionSite x i j s t) j = sectionSite x i j s (t+1) :=
    nextSite_update _ _ _
  have tr (f : ZMod n → ZMod 2) : (∑ s, f (s+1)) = ∑ s, f s :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  have hi (s : ZMod n) :
      (∑ t, a (sectionSite x i j s (t+1),i)) = ∑ t, a (sectionSite x i j s t,i) :=
    tr (fun t => a (sectionSite x i j s t,i))
  have hj :
      (∑ s, ∑ t, a (sectionSite x i j (s+1) t,j)) =
        ∑ s, ∑ t, a (sectionSite x i j s t,j) :=
    tr (fun s => ∑ t, a (sectionSite x i j s t,j))
  simp only [bitPeriod, bitBoundary, sectionSite_step x h, h₁, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hi, hj, add_sub_cancel_left, sub_self]

theorem sheetBit_nonexact (n : ℕ) [NeZero n] :
    ¬ ∃ a : BoxEdge n → ZMod 2, bitBoundary a = sheetBit := by
  rintro ⟨a,ha⟩
  have hp := bitBoundary_period a (0 : BoxSite n) (i := 0) (j := 1) (by decide)
  rw [ha, sheetBit_period _ (by decide)] at hp
  simp at hp

end XuGap

#print axioms XuGap.sheetBit_face
#print axioms XuGap.sheetBit_across
#print axioms XuGap.sheetBit_closed
#print axioms XuGap.sectionSite_step
#print axioms XuGap.sheetBit_period
#print axioms XuGap.bitBoundary_period
#print axioms XuGap.sheetBit_nonexact
