import PhysicalSector.WavePrimitive

/-! A closed transverse two-form times a finite null wave. The potential
is in radial gauge on all of real four-space. -/
noncomputable section
open LatticeGap
open scoped ContDiff
namespace PhysicalSector

structure Polarized (p : Fin 4 → ℂ) (F : Fin 4 → Fin 4 → ℂ) : Prop where
  skew : ∀ i j, F j i = - F i j
  closed : ∀ i j k, p i * F k j - p j * F k i = p k * F i j
  transverse : ∀ j, ∑ i, p i * F i j = 0

variable {p : Fin 4 → ℂ} {F : Fin 4 → Fin 4 → ℂ}

theorem Polarized.radial (h : Polarized p F) (x : R4) :
    ∑ j, (x j:ℂ) * plane (fun i => F i j) x = 0 := by
  let s := ∑ j, ∑ i, (x j:ℂ) * ((x i:ℂ) * F i j)
  have e : s = -s := by
    dsimp [s]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.skew i j]
    ring
  simp_rw [plane_apply, Finset.mul_sum]
  change s = 0
  linear_combination e / 2

theorem Polarized.radial_closed (h : Polarized p F) (x : R4) (i j : Fin 4) :
    p i * plane (fun k => F k j) x - p j * plane (fun k => F k i) x =
      plane p x * F i j := by
  simp only [plane_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (x k:ℂ) * h.closed i j k

theorem Polarized.potential (h : Polarized p F) (n : ℕ) :
    ∃ A : Fin 4 → R4 → ℂ, (∀ j, ContDiff ℝ ∞ (A j)) ∧
      (∀ x, ∑ j, (x j:ℂ) * A j x = 0) ∧
      ∀ i j x, partialD i (A j) x - partialD j (A i) x = F i j * wave p n x := by
  obtain ⟨f,g,hf,hd,he⟩ := radial_primitive p n
  refine ⟨fun j x => plane (fun i => F i j) x * f x, fun _ => (plane _).contDiff.mul hf,
    fun x => ?_, fun i j x => ?_⟩
  · simp_rw [← mul_assoc, ← Finset.sum_mul, h.radial, zero_mul]
  rw [product_partial (plane _).contDiff hf, product_partial (plane _).contDiff hf,
    hd, hd, plane_partial, plane_partial, h.skew i j, ← he]
  linear_combination g x * h.radial_closed x i j

theorem Polarized.divergence (h : Polarized p F) (n : ℕ) (j : Fin 4) (x : R4) :
    ∑ i, partialD i (fun y => F i j * wave p n y) x = 0 := by
  cases n with
  | zero => simp [wave_base, partialD]
  | succ n =>
    have e (i : Fin 4) :
        partialD i (fun y => F i j * wave p (n+1) y) x = p i * F i j * wave p n x := by
      change partialD i (F i j • wave p (n+1)) x = _
      rw [scale_partial (wave_smooth _ _), wave_derivative]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [e, ← Finset.sum_mul, h.transverse, zero_mul]

#print axioms PhysicalSector.Polarized
#print axioms PhysicalSector.Polarized.radial
#print axioms PhysicalSector.Polarized.radial_closed
#print axioms PhysicalSector.Polarized.potential
#print axioms PhysicalSector.Polarized.divergence
end PhysicalSector
