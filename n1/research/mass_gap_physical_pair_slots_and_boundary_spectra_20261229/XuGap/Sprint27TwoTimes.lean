import XuGap.Sprint27HeldChain

/-!
# Return to the measured source on U01, including shared noise births

For two ordinary rows at widths 3^r and 3^s the shared independent noise
contributes a sum over births strictly below min r s (zero-based).
No inverse or nonvanishing of the microscopic Pfaffian is needed.
-/
noncomputable section
namespace XuGap.Sprint27
open MeasureTheory ExteriorAlgebra
open XuGap.MagneticGrid (Chain)
open XuGap.ActualFiniteSU2OverlapU01
variable {n m k : ℕ} [NeZero n] {W α : Type} [AddCommGroup W] [Module ℂ W]
  [MeasurableSpace α] {z : Chain n m}

/-- Lattice spacing times the charge pairing of the retained v-columns,
as in the Joint Kernel formula. No Hermitian conjugation. -/
def birthScale (a : ℝ) (v w : Slot n → ℂ) : ℂ :=
  (a : ℂ) * ∑ i, ∑ j, v i * ((charge : Op n)⁻¹ i j) * w j

def births (l : ℕ) (c : ℂ) : List (PairData (Tags 2)) :=
  (List.range l).map fun i =>
    (c * 3 ^ i, basisLetter (0 : Fin 2), basisLetter (1 : Fin 2))

theorem shared_births (l : ℕ) (c : ℂ) :
    ((births l c).map (wedgeRead (coord 0) (coord 1))).sum = c * (3 ^ l - 1) / 2 := by
  induction l with
  | zero => simp [births]
  | succ l ih =>
    have b : births (l+1) c = births l c ++
        [(c * 3 ^ l, basisLetter (0 : Fin 2), basisLetter (1 : Fin 2))] := by
      simp [births, List.range_succ]
    rw [b, List.map_append, List.sum_append, ih]
    simp [wedgeRead, coord_basis, pow_succ]
    ring

theorem labels_two : labels (Finset.univ : Finset (Fin 2)) = [coord 0,coord 1] := by
  rw [labels, Fin.sort_univ]
  rfl

theorem ordinary_vacuum (U : Config n) (m₀ : ℝ) (f : Fin k → Slot n → ℂ) :
    coeff [] (map (fstTag (Tags k) (Fine n)) (ordinary U m₀ f)) = vacuum U m₀ := by
  have h := projected_ordinary U m₀ f ∅
  simp only [labels, Finset.sort_empty, List.map_nil] at h
  have e := rawRows_ofFn U m₀ (fun j : Fin 0 => (Fin.elim0 j : Slot n → ℂ))
  rw [List.ofFn_zero, leftSourceCoefficient, fieldWord_empty] at e
  simpa using h.trans e

theorem ordinary_two (U : Config n) (m₀ : ℝ) (f : Fin 2 → Slot n → ℂ) :
    coeff [coord 0,coord 1] (map (fstTag (Tags 2) (Fine n)) (ordinary U m₀ f)) =
      leftSourceCoefficient U m₀ 2 f := by
  rw [← labels_two, projected_ordinary, Fin.sort_univ, ← List.ofFn_eq_map, rawRows_ofFn]

/-- Each tag uses the deterministic fine row √a v. -/
def signal (a : ℝ) (v : Fin 2 → Slot n → ℂ) (j : Fin 2) (i : Slot n) :=
  (Real.sqrt a : ℂ) * v j i

def birthList (a : ℝ) (r s : ℕ) (v : Fin 2 → Slot n → ℂ) :=
  births (min r s) (birthScale a (v 0) (v 1))

def twoRead (U : Config n) (m₀ a : ℝ) (r s : ℕ) (v : Fin 2 → Slot n → ℂ) :=
  leftSourceCoefficient U m₀ 2 (signal a v) +
    birthScale a (v 0) (v 1) * (3 ^ min r s - 1) / 2 * vacuum U m₀

theorem two_return (U : Config n) (m₀ a : ℝ) (r s : ℕ) (v : Fin 2 → Slot n → ℂ)
    (B : Fine n →ₗ[ℂ] W) :
    coeff [] (extract (labels Finset.univ) (reset (microContact n) B
      (noisy U m₀ (signal a v) (birthList a r s v)))) = twoRead U m₀ a r s v := by
  rw [projected_noisy, labels_two, double_contact, ordinary_two, ordinary_vacuum,
    birthList, shared_births, twoRead]

def twoDensity (β m₀ a : ℝ) (r s : ℕ) (v : Config n → Fin 2 → Slot n → ℂ)
    (U : Config n) : ℂ :=
  (gaugeDensity β U : ℂ) * twoRead U m₀ a r s (v U)

def twoHeld (aux : Aux z α (Fine n) W) (β m₀ a : ℝ) (r s : ℕ)
    (v : Config n → Fin 2 → Slot n → ℂ) :=
  held aux (fun U => (gaugeDensity β U : ℂ)) (labels Finset.univ) (microContact n)
    (fun U => noisy U m₀ (signal a (v U)) (birthList a r s (v U))) []

theorem held_two (aux : Aux z α (Fine n) W) (β m₀ a : ℝ) (r s : ℕ)
    (v : Config n → Fin 2 → Slot n → ℂ) :
    twoHeld aux β m₀ a r s v = complexOut z (twoDensity β m₀ a r s v) := by
  rw [twoHeld, held_empty]
  apply congrArg (complexOut z)
  funext U
  rw [fineRead, twoDensity, ← empty_return _ (microContact n)
    (LinearMap.id : Fine n →ₗ[ℂ] Fine n), two_return]

theorem integrate_two (aux : Aux z α (Fine n) W) (β m₀ a : ℝ) (r s : ℕ)
    (v : Config n → Fin 2 → Slot n → ℂ)
    (hf : Measurable (twoDensity β m₀ a r s v))
    (hi : Integrable (twoDensity β m₀ a r s v) (linkMeasure n)) :
    Integrable (twoHeld aux β m₀ a r s v) (linkMeasure m) ∧
    (∫ Y, twoHeld aux β m₀ a r s v Y ∂linkMeasure m) =
      ∫ U, twoDensity β m₀ a r s v U ∂linkMeasure n := by
  rw [held_two]
  exact complexOut_integral z _ hf hi

/-- For every number of already selected rows, return to the literal U01
field numerator with its own original gauge weight. -/
theorem integrate_numerator (aux : Aux z α (Fine n) W) (β m₀ : ℝ)
    (f : Config n → Fin k → Slot n → ℂ)
    (hf : Measurable (fun U => (gaugeDensity β U : ℂ) * fieldWord U m₀ k (f U)))
    (hi : Integrable (fun U => (gaugeDensity β U : ℂ) * fieldWord U m₀ k (f U)) (linkMeasure n)) :
    (∫ Y, held aux (fun U => (gaugeDensity β U : ℂ) * phase k) (labels Finset.univ)
      (microContact n) (fun U => ordinary U m₀ (f U)) [] Y ∂linkMeasure m) =
      numerator β m₀ k f := by
  have e : fineRead (fun U => (gaugeDensity β U : ℂ) * phase k) (labels Finset.univ)
      (fun U => ordinary U m₀ (f U)) =
      (fun U => (gaugeDensity β U : ℂ) * fieldWord U m₀ k (f U)) := by
    funext U
    rw [fineRead, mul_assoc, ← empty_return _ (microContact n)
      (LinearMap.id : Fine n →ₗ[ℂ] Fine n), field_return]
  rw [held_empty, e]
  exact (complexOut_integral z _ hf hi).2

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.shared_births
#print axioms XuGap.Sprint27.labels_two
#print axioms XuGap.Sprint27.ordinary_vacuum
#print axioms XuGap.Sprint27.ordinary_two
#print axioms XuGap.Sprint27.two_return
#print axioms XuGap.Sprint27.held_two
#print axioms XuGap.Sprint27.integrate_two
#print axioms XuGap.Sprint27.integrate_numerator
