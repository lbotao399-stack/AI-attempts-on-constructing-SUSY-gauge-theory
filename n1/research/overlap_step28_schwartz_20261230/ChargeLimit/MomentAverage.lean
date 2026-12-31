import ChargeLimit.WardForm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Averaged compact vacuum moments. The linear functional is only a
convenient way to evaluate a finite expansion. Its values above the
specified order do not enter any estimate. -/
noncomputable section
open MeasureTheory Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment
open Classical

/-- The value off the set of kinematic sectors is immaterial for an
almost-everywhere Wightman realization. -/
def value (T : QuantumTheory) : Family →ₗ[ℂ] ℂ :=
  if V : Kinematics T then (matrixElement (vacuum V) (vacuum V)).comp (LinearMap.proj T)
  else 0

lemma value_eq {T : QuantumTheory} (V : Kinematics T) (A : Family) :
    value T A = ⟪T.vacuum,(A T (vacuum V):T.H)⟫_ℂ := by
  rw [value,dif_pos V]
  rfl

abbrev Functional := Family →ₗ[ℂ] ℂ

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    {A B : Family} {M N : Functional} {n : ℕ}

/-- Only ordinary smeared Wightman words, including order zero. -/
def Raw (P : Measure S) (T : S → QuantumTheory) (n : ℕ) : Prop :=
  ∀ w : Word, CompactWord w → w.length ≤ n →
    Integrable (fun s => value (T s) (fun R => product R w)) P

lemma Raw.integrable (h : Raw P T n) (ha : A ∈ words n) :
    Integrable (fun s => value (T s) A) P := by
  induction ha using Submodule.span_induction with
  | mem _ hA =>
    obtain ⟨w,hw,hl,rfl⟩ := hA
    exact h w hw hl
  | zero => simp
  | add _ _ _ _ ih ik => simp only [map_add]; exact ih.add ik
  | smul z _ _ ih => simp only [map_smul,smul_eq_mul]; exact ih.const_mul z

structure Represents (P : Measure S) (T : S → QuantumTheory) (n : ℕ)
    (M : Functional) : Prop where
  raw : Raw P T n
  average : ∀ {A}, A ∈ words n → M A = ∫ s, value (T s) A ∂P

theorem Raw.represents (h : Raw P T n) : ∃ M, Represents P T n M := by
  let L : words n →ₗ[ℂ] ℂ := {
    toFun := fun A => ∫ s, value (T s) A.val ∂P
    map_add' := by
      intro A B
      simp only [Submodule.coe_add,map_add]
      exact integral_add (h.integrable A.property) (h.integrable B.property)
    map_smul' := by
      intro z A
      simp only [RingHom.id_apply,Submodule.coe_smul,map_smul,smul_eq_mul,integral_const_mul] }
  obtain ⟨M,hM⟩ := L.exists_extend
  exact ⟨M,h,fun {A} ha => DFunLike.congr_fun hM ⟨A,ha⟩⟩

/-- Agreement on the raw moments is the whole requirement on M. -/
theorem represents_iff (h : Raw P T n) : Represents P T n M ↔
    ∀ w : Word, CompactWord w → w.length ≤ n →
      M (fun R => product R w) = ∫ s, value (T s) (fun R => product R w) ∂P := by
  refine ⟨fun hm _ hw hl => hm.average (word hw hl),fun he => ⟨h,?_⟩⟩
  intro A ha
  obtain ⟨N,hN⟩ := h.represents
  rw [← hN.average ha]
  induction ha using Submodule.span_induction with
  | mem _ hA =>
    obtain ⟨w,hw,hl,rfl⟩ := hA
    exact (he w hw hl).trans (hN.average (word hw hl)).symm
  | zero => simp
  | add _ _ _ _ ih ik => rw [map_add,map_add,ih,ik]
  | smul z _ _ ih => rw [map_smul,map_smul,ih]

lemma Represents.congr (h : Represents P T n M) (ha : A ∈ words n)
    (hb : B ∈ words n) (he : ∀ᵐ s ∂P, value (T s) A = value (T s) B) : M A = M B := by
  rw [h.average ha,h.average hb]
  exact integral_congr_ae he

/-- Real parts of positive vacuum expressions cannot cancel across
sectors. Null sets may depend on the expression. -/
theorem Represents.positive_zero (h : Represents P T n M) (ha : A ∈ words n)
    (hz : (M A).re = 0) (hp : ∀ᵐ s ∂P, 0 ≤ (value (T s) A).re) :
    ∀ᵐ s ∂P, (value (T s) A).re = 0 := by
  have hi := h.raw.integrable ha
  refine (integral_eq_zero_iff_of_nonneg_ae hp hi.re).mp ?_
  rw [h.average ha] at hz
  exact (integral_re hi).trans hz

end ChargeLimit.Physical.Moment
