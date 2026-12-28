import XuGap.BoxHaar
import XuGap.EdgeMatrix

/-!
# Four antiperiodic adjoint shifts

The scalar minus sign occurs exactly on the step into the zero
representative on each circle. A contractible square has no sign.
No assumption on the index or the global holonomies is used.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Quaternion ComplexConjugate
namespace XuGap

abbrev SiteColor (n : ℕ) := BoxSite n × Fin 3

variable {n : ℕ}

def spinSeam (x : BoxSite n) (i : Fin 4) : ℂ :=
  if x i + 1 = 0 then -1 else 1

theorem spinSeam_real (x : BoxSite n) (i : Fin 4) : conj (spinSeam x i) = spinSeam x i := by
  unfold spinSeam
  split <;> simp

theorem spinSeam_across (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    spinSeam (nextSite x i) j = spinSeam x j := by
  simp [spinSeam, nextSite, Pi.single_apply, h.symm]

def signedLink (U : BoxGauge n) (i : Fin 4) (x : BoxSite n) : Matrix (Fin 3) (Fin 3) ℂ :=
  spinSeam x i • adjColor (U (x,i))

theorem signedLink_unitary (U : BoxGauge n) (i : Fin 4) (x : BoxSite n) :
    signedLink U i x ∈ unitary _ := by
  have h := adjColor_unitary (U (x,i))
  unfold signedLink spinSeam
  split
  · simp only [neg_smul, one_smul]
    simpa only [unitary.mem_iff, star_neg, neg_mul_neg] using h
  · simpa only [one_smul]

theorem signedLink_real (U : BoxGauge n) (i : Fin 4) (x : BoxSite n) (a b : Fin 3) :
    conj (signedLink U i x a b) = signedLink U i x a b := by
  simp only [signedLink, Matrix.smul_apply, smul_eq_mul, map_mul, spinSeam_real, adjColor_real]

theorem signedLink_square (U : BoxGauge n) (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    signedLink U i x * signedLink U j (nextSite x i) =
    adjColor (squarePath U x i j) *
      (signedLink U j x * signedLink U i (nextSite x j)) := by
  have hp : squarePath U x i j * (U (x,j) * U (nextSite x j,i)) =
      U (x,i) * U (nextSite x i,j) := by
    simp only [squarePath, mul_assoc, inv_mul_cancel_left]
    simp
  simp only [signedLink, spinSeam_across x h, spinSeam_across x h.symm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← adjColor_mul, hp]
  rw [smul_comm]

variable [NeZero n]

def adjShift (U : BoxGauge n) (i : Fin 4) : Matrix (SiteColor n) (SiteColor n) ℂ :=
  edgeMatrix (fun x => nextSite x i) (signedLink U i)

theorem adjShift_unitary (U : BoxGauge n) (i : Fin 4) :
    adjShift U i ∈ unitary _ :=
  edgeMatrix_unitary (Equiv.addRight (Pi.single i 1)) _ (signedLink_unitary U i)

omit [NeZero n] in
theorem adjShift_real (U : BoxGauge n) (i : Fin 4) (a b : SiteColor n) :
    conj (adjShift U i a b) = adjShift U i a b := by
  simp only [adjShift, edgeMatrix, of_apply]
  split
  · apply signedLink_real
  · simp

omit [NeZero n] in
theorem adjShift_continuous (i : Fin 4) :
    Continuous (fun U : BoxGauge n => adjShift U i) := by
  apply edgeMatrix_continuous
  intro x a b
  have h : Continuous (fun U : BoxGauge n => adjColor (U (x,i))) :=
    adjColor_continuous.comp (continuous_apply _)
  exact continuous_const.mul ((continuous_apply b).comp ((continuous_apply a).comp h))

def adjFace (U : BoxGauge n) (i j : Fin 4) : Matrix (SiteColor n) (SiteColor n) ℂ :=
  edgeMatrix id (fun x => adjColor (squarePath U x i j))

theorem adjShift_square (U : BoxGauge n) {i j : Fin 4} (h : i ≠ j) :
    adjShift U i * adjShift U j = adjFace U i j * (adjShift U j * adjShift U i) := by
  simp only [adjShift, adjFace, edgeMatrix_mul, Function.comp_def, id_eq,
    nextSite_commute _ i j, signedLink_square U _ h]

theorem adjFace_small {U : BoxGauge n} {β : ℝ} (hu : gaugeDensity β U ≠ 0)
    {i j : Fin 4} (h : i ≠ j) : ‖adjFace U i j - 1‖ ≤ 1 / 60 := by
  apply edgeMatrix_diag_sub_one _ (by norm_num)
  intro x
  apply (adjColor_norm _).trans
  linarith [gaugeDensity_cap hu x i j h]

theorem adjShift_switch {U : BoxGauge n} {β : ℝ} (hu : gaugeDensity β U ≠ 0)
    {i j : Fin 4} (h : i ≠ j) :
    ‖adjShift U i * adjShift U j - adjShift U j * adjShift U i‖ ≤ 1 / 60 := by
  have ha := (unitary (Matrix (SiteColor n) (SiteColor n) ℂ)).mul_mem
    (adjShift_unitary U j) (adjShift_unitary U i)
  rw [adjShift_square U h, ← sub_one_mul, CStarRing.norm_mul_mem_unitary _ ha]
  exact adjFace_small hu h

theorem adjShift_trivial (i j : Fin 4) : Commute (adjShift (1 : BoxGauge n) i)
    (adjShift 1 j) := by
  by_cases h : i = j
  · rw [h]
  · show adjShift 1 i * adjShift 1 j = adjShift 1 j * adjShift 1 i
    rw [adjShift_square _ h]
    simp only [adjFace, squarePath_one, adjColor_one, edgeMatrix_id, one_mul]

def colorGauge (g : BoxSite n → GaugeSU) : Matrix (SiteColor n) (SiteColor n) ℂ :=
  edgeMatrix id (fun x => adjColor (g x))

theorem colorGauge_unitary (g : BoxSite n → GaugeSU) :
    colorGauge g ∈ unitary _ :=
  edgeMatrix_unitary (Equiv.refl _) _ (fun x => adjColor_unitary (g x))

theorem adjShift_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (i : Fin 4) :
    adjShift (gaugeChange g U) i = colorGauge g * adjShift U i * star (colorGauge g) := by
  have hid : ∀ x y : BoxSite n, id x = y ↔ id y = x := fun _ _ => eq_comm
  unfold colorGauge adjShift signedLink
  simp only [edgeMatrix_star _ _ hid, edgeMatrix_mul, id_eq,
    Function.comp_def, gaugeChange, adjColor_mul, adjColor_star,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem adjShift_flat_switch (i j : Fin 4) :
    ‖adjShift (1 : BoxGauge n) i * adjShift 1 j - adjShift 1 j * adjShift 1 i‖ ≤ 0 := by
  rw [(adjShift_trivial i j).eq, sub_self, norm_zero]

/-- On a finite circle a section fixed by a one-step antiperiodic shift vanishes. -/
theorem seamCircle_zero (f : ZMod n → ℂ)
    (h : ∀ t, f t = (if t + 1 = 0 then -1 else 1) * f (t + 1)) : ∀ t, f t = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hh (k : ℕ) (hk : k < n) : f k = f 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      have hnz : (k : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hz
        have hv := ZMod.val_natCast_of_lt hk
        rw [hz, ZMod.val_zero] at hv
        exact (Nat.succ_ne_zero _ hv.symm).elim
      have hc := h k
      rw [if_neg hnz, one_mul] at hc
      rw [Nat.cast_succ, ← hc, ih (Nat.lt_of_succ_lt hk)]
  have he : ((n-1 : ℕ) : ZMod n) + 1 = 0 := by
    rw [← Nat.cast_succ, show (n - 1).succ = n by omega, ZMod.natCast_self]
  have hz := h (n-1 : ℕ)
  rw [hh _ (Nat.sub_lt hn (by decide)), he, if_pos rfl, neg_one_mul] at hz
  have hz' : f 0 = 0 := by
    have h2 : (2 : ℂ) * f 0 = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hz
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  intro t
  simpa only [ZMod.natCast_zmod_val, hz'] using hh t.val (ZMod.val_lt t)

omit [NeZero n] in
theorem nextSite_update (x : BoxSite n) (i : Fin 4) (t : ZMod n) :
    nextSite (Function.update x i t) i = Function.update x i (t + 1) := by
  funext j
  by_cases h : j = i <;> simp [nextSite, Pi.single_apply, Function.update, h]

theorem adjShift_no_fixed (i : Fin 4) (v : SiteColor n → ℂ)
    (h : adjShift 1 i *ᵥ v = v) : v = 0 := by
  have hh (x : BoxSite n) (a : Fin 3) :
      v (x,a) = spinSeam x i * v (nextSite x i,a) := by
    have he := congrFun h.symm (x,a)
    simpa only [adjShift, edgeMatrix_mulVec, signedLink, Pi.one_apply, adjColor_one,
      smul_mulVec_assoc, one_mulVec, Pi.smul_apply, smul_eq_mul] using he
  funext ⟨x,a⟩
  let f : ZMod n → ℂ := fun t => v (Function.update x i t,a)
  have hi (t : ZMod n) : f t = (if t + 1 = 0 then -1 else 1) * f (t + 1) := by
    simpa only [f, spinSeam, Function.update_self, nextSite_update] using
      hh (Function.update x i t) a
  simpa only [f, Function.update_eq_self] using seamCircle_zero f hi (x i)

end XuGap

#print axioms XuGap.spinSeam_real
#print axioms XuGap.spinSeam_across
#print axioms XuGap.signedLink_unitary
#print axioms XuGap.signedLink_real
#print axioms XuGap.signedLink_square
#print axioms XuGap.adjShift_unitary
#print axioms XuGap.adjShift_real
#print axioms XuGap.adjShift_continuous
#print axioms XuGap.adjShift_square
#print axioms XuGap.adjFace_small
#print axioms XuGap.adjShift_switch
#print axioms XuGap.adjShift_trivial
#print axioms XuGap.colorGauge_unitary
#print axioms XuGap.adjShift_gauge
#print axioms XuGap.adjShift_flat_switch
#print axioms XuGap.seamCircle_zero
#print axioms XuGap.nextSite_update
#print axioms XuGap.adjShift_no_fixed
