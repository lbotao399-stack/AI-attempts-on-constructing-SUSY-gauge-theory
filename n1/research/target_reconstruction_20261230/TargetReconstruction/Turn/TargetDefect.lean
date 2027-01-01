import TargetReconstruction.Turn.Nodes
import TargetReconstruction.TargetLabels.Wightman

/-! # `TargetDefect` from its parts -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

private theorem timed_unit {V : Type} [AddCommGroup V] [Module ℂ V] (e : (Field → ℂ) →ₗ[ℂ] V) (l : Field) : timed e (unit l) = timeFactor l • e (unit l) := by
  rw [← map_smul]
  change e ((LinearMap.pi fun l => timeFactor l • LinearMap.proj l) (Pi.single l 1)) = _
  congr 1
  ext m
  by_cases h : m = l
  · subst h; simp [unit]
  · simp [unit, h]

private theorem timeFactor_ne (l : Field) : timeFactor l ≠ 0 := by
  cases l <;> simp only [timeFactor] <;> [skip; split_ifs] <;> simp

open Classical in
theorem targetDefect_of (hl : LabelTurn) (hf : FieldTurn) : TargetDefect := by
  intro V _ _ o o' e N F Z ht he hF hZ i j ne A B q l x U
  have hD := hl o' ht i j ne A B q
  have expand (v : Field → ℂ) (y U) : F.φ (e v) y U = ∑ k, (v k / timeFactor k) • ∑ m, Z k m • latticeField y U m := by
    have hv : v = ∑ k, (v k / timeFactor k) • (timeFactor k • unit k) := by
      ext m
      simp only [smul_smul, div_mul_cancel₀ _ (timeFactor_ne _)]
      simp [unit, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hF k y U
    rw [show timed e (Pi.single k 1) = timeFactor k • e (unit k) from timed_unit e k] at this
    simp only [map_smul, Pi.smul_apply] at this
    rw [this]
  have par : (if AtQuarterSeam j x then o.par (timed e (unit l)) else timed e (unit l)) = (if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) • timed e (unit l) := by
    have p : AtQuarterSeam j x → o.par (timed e (unit l)) = (if l.fermionic then -1 else 1 : ℂ) • timed e (unit l) := by
      intro _
      rw [timed_unit, map_smul]
      have : o.par (e (unit l)) = e (o'.par (unit l)) := (he _ _).symm
      rw [this]
      cases l with
      | bilinear u => rw [show unit (.bilinear u) = Pi.single (.bilinear u) 1 from rfl, _root_.TargetReconstruction.par_bilinear ht]; simp [Field.fermionic]
      | strength ρ σ α => rw [show unit (.strength ρ σ α) = Pi.single (.strength ρ σ α) 1 from rfl, _root_.TargetReconstruction.par_strength ht]; simp [Field.fermionic]
    by_cases a : AtQuarterSeam j x
    · simp [a, p a]
    · simp [a]
  have turned : F.φ (o.rot (A,B) (timed e (unit l))) (quarterSite i j x) U = ∑ m, (turnMatrix o' A B * Z) l m • latticeField (quarterSite i j x) U m := by
    rw [timed_unit, map_smul, ← he, ← map_smul, expand]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [turnMatrix, Pi.smul_apply, smul_eq_mul]
  have field : quarterGluino i j (F.φ (timed e (unit l)) x (quarterLinks i j U)) = (if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) •
      (∑ m, (Z * turnMatrix o' A B) l m • latticeField (quarterSite i j x) U m + ∑ m, Z l m • cornerDefect i j (quarterSite i j x) U m) := by
    have := hF l x (quarterLinks i j U)
    rw [show timed e (unit l) = timed e (Pi.single l 1) from rfl, this, map_sum]
    have step (m) : quarterGluino i j (Z l m • latticeField x (quarterLinks i j U) m) = (if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) •
        (Z l m • ∑ k, quarterLabel i j m k • latticeField (quarterSite i j x) U k + Z l m • cornerDefect i j (quarterSite i j x) U m) := by
      by_cases c : l.fermionic ↔ m.fermionic
      · rw [map_smul, hf N i j ne x U m]
        simp only [c, smul_add, smul_comm (Z l m)]
      · simp [hZ l m c]
    have order : ∑ m, Z l m • ∑ k, quarterLabel i j m k • latticeField (quarterSite i j x) U k =
        ∑ m, (Z * turnMatrix o' A B) l m • latticeField (quarterSite i j x) U m := by
      rw [hD]
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun m _ => step m, ← Finset.smul_sum, Finset.sum_add_distrib, order]
  unfold SiteFields.siteDefect
  rw [par, map_smul, map_smul]
  change (_ : ℂ) • F.φ (o.rot (A,B) (timed e (unit l))) (quarterSite i j x) U - _ = _
  rw [turned, field]
  refine (smul_sub _ _ _).symm.trans ?_
  refine congrArg _ ?_
  have split : ∑ m, (turnMatrix o' A B * Z - Z * turnMatrix o' A B) l m • latticeField (quarterSite i j x) U m =
      ∑ m, (turnMatrix o' A B * Z) l m • latticeField (quarterSite i j x) U m - ∑ m, (Z * turnMatrix o' A B) l m • latticeField (quarterSite i j x) U m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [Matrix.sub_apply, sub_smul]
  rw [split]
  exact (sub_sub _ _ _).symm

end
end TargetReconstruction
