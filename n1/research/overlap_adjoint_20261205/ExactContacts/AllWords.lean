import ExactContacts.SourceVariation

/-!
# A single modulus for all ordered linear sources of A and P
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

variable {n : ℕ} [NeZero n] {D V : Op n}
attribute [local instance] slot_nonzero

omit [NeZero n] in
theorem source_line (D : Op n) (m : ℝ) :
    orderedMatrix (charge * Marked.deformed D m) =
    orderedMatrix (charge * D) + (m:ℂ) • orderedMatrix (charge * (1-D)) := by
  rw [Marked.deformed,mul_add,mul_smul_comm]
  rfl

def price (f : Fin k → Slot n → ℂ) :=
  Real.exp 1 * (∏ i, len (f i)) * ↑((slotCount n-k)/2 : ℕ)

omit [NeZero n] in
theorem price_nonneg (f : Fin k → Slot n → ℂ) : 0 ≤ price f :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => len_nonneg _))
    (Nat.cast_nonneg _)

variable {x y : ℝ} (p : -1 ≤ x) (q : x ≤ y) (r : y ≤ 1) (f : Fin k → Slot n → ℂ)

include p q r

theorem overlap_words (v : star V * V = 1) (d : D = (1/2:ℂ) • (1+V))
    (s : Skew (orderedMatrix (charge * D))) :
    ‖gaussian (charge * Marked.deformed D y) (Occupied.blade f) -
      gaussian (charge * Marked.deformed D x) (Occupied.blade f)‖ ≤ price f * (y-x) := by
  rw [gaussian_blade,gaussian_blade,source_line,source_line]
  have t := word_interval (slot_even n) s (pencil_skew s) (orderRows f) q (by
    intro m h
    rw [←source_line]
    exact pencil_bound v d (p.trans h.1) (h.2.trans r))
  have e (i : Fin k) : len (orderRows f i) = len (f i) := len_order _
  simp only [e,←mul_assoc] at t
  exact t.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (price_nonneg f)
    (pencil_slope v d)) (sub_nonneg.mpr q))

variable {β : ℝ} {U : Config n}

theorem ordinary_words (a : gaugeDensity β U ≠ 0) :
    ‖fieldWord U y k f - fieldWord U x k f‖ ≤ price f * (y-x) := by
  have w (m : ℝ) : Marked.deformed (overlap U) m = massive U m := by
    unfold Marked.deformed massive
    push_cast
    module
  have h : Skew (orderedMatrix (charge * overlap U)) := by
    have b := skew_majorana β U 0 a
    rwa [majoranaMatrix,←w,Marked.deformed_zero] at b
  have e := overlap_words (D:=overlap U) p q r f (unitary_factor β U a) rfl h
  rw [w,w,gaussian_blade,gaussian_blade] at e
  exact e

theorem magnetic_words (a : LatticeGap.Magnetic.gaugeDensity β U ≠ 0) :
    ‖gaussian (LatticeGap.Magnetic.majorana U y) (Occupied.blade f) -
      gaussian (LatticeGap.Magnetic.majorana U x) (Occupied.blade f)‖ ≤ price f * (y-x) := by
  obtain ⟨s,t⟩ := Recon.Flux.fluxUnitary n β U a
  have z : star (chir * polarity (LatticeGap.Magnetic.wilsonH U)) *
      (chir * polarity (LatticeGap.Magnetic.wilsonH U)) = 1 := by
    rw [star_mul,s,chir_star,mul_assoc,←mul_assoc chir,chir_sq,one_mul,t]
  have e := overlap_words p q r f z rfl (Marked.skew_ordered (Marked.magnetic_gw a).skew)
  change ‖gaussian (charge * Marked.deformed (LatticeGap.Magnetic.overlap U) y) (Occupied.blade f) -
    gaussian (charge * Marked.deformed (LatticeGap.Magnetic.overlap U) x) (Occupied.blade f)‖ ≤ _ at e
  rw [Marked.deform_eq,Marked.deform_eq] at e
  exact e

end ExactContacts.Majorana
