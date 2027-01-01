import XuGap.TimelikeKernel

/-!
# Conservation of the timelike projection by each compressed supercharge
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem commute_of_kernel {P Q V : H →L[ℂ] H}
    (hp : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ) (hi : ∀ x, P (P x) = P x)
    (had : ∀ x y, ⟪Q x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hq : ∀ x, P x = 0 → P (Q x) = 0) (hv : ∀ x, P x = 0 → P (V x) = 0) :
    Commute P Q := by
  show P * Q = Q * P
  apply ContinuousLinearMap.ext
  intro x
  have h (y : H) : P (y-P y) = 0 := by rw [map_sub,hi,sub_self]
  have hx := hq _ (h x)
  rw [map_sub,map_sub,sub_eq_zero] at hx
  rw [mul_apply_eq_comp,hx,mul_apply_eq_comp]
  apply ext_inner_right ℂ
  intro y
  have hy := hv _ (h y)
  rw [map_sub,map_sub,sub_eq_zero] at hy
  rw [hp,had,had,hp,hp,hy]

variable {D : Submodule ℂ H} {S : Superalgebra D} {F P : ℝ → H →L[ℂ] H}
  {r : EnergyCut (S.P 0) F} {E : ℝ}

theorem JointInterior.invariant (a : JointInterior S r P) (he : 0 < E)
    (i : Fin 2) (x : H) (hx : P E x = 0) :
    P E (S.cutQ r he.le i x) = 0 ∧ P E (S.cutBar r he.le i x) = 0 := by
  have hq : r.core he.le (S.cutQ r he.le i x) = S.Q i (r.core he.le x) :=
    Subtype.ext (S.preserve r he.le (r.core_fixed he.le x) i).1
  have hb : r.core he.le (S.cutBar r he.le i x) = S.bar i (r.core he.le x) :=
    Subtype.ext (S.preserve r he.le (r.core_fixed he.le x) i).2
  rw [a.kernel he] at hx
  rw [a.kernel he,a.kernel he,hq,hb,← Module.End.mul_apply,← Module.End.mul_apply,
    (mass_commute S (fun μ => S.commQ μ i)).eq,(mass_commute S (fun μ => S.commBar μ i)).eq,
    Module.End.mul_apply,Module.End.mul_apply,hx,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

theorem JointInterior.commute [CompleteSpace H] (a : JointInterior S r P) (he : 0 < E)
    (i : Fin 2) :
    Commute (P E) (S.cutQ r he.le i) ∧ Commute (P E) (S.cutBar r he.le i) := by
  have h := a.invariant he i
  have hq : ∀ x y, ⟪S.cutQ r he.le i x,y⟫_ℂ = ⟪x,S.cutBar r he.le i y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right,S.cut_adjoint]
  have hb : ∀ x y, ⟪S.cutBar r he.le i x,y⟫_ℂ = ⟪x,S.cutQ r he.le i y⟫_ℂ := by
    intro x y
    rw [← S.cut_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact ⟨commute_of_kernel (a.hermitian E he) (a.idem E he) hq
      (fun x hx => (h x hx).1) (fun x hx => (h x hx).2),
    commute_of_kernel (a.hermitian E he) (a.idem E he) hb
      (fun x hx => (h x hx).2) (fun x hx => (h x hx).1)⟩

theorem Superalgebra.vacuum_cut (S : Superalgebra D) {r : EnergyCut (S.P 0) F}
    (he : 0 < E) (Ω : D) (hΩ : S.P 0 Ω = 0) (i : Fin 2) :
    S.cutQ r he.le i Ω = 0 ∧ S.cutBar r he.le i Ω = 0 := by
  have h : F E Ω = (Ω : H) := by
    have hs := r.high E he.le Ω
    rw [hΩ,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at hs
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right hs he))).symm
  have e : r.core he.le Ω = Ω := Subtype.ext h
  change (S.Q i (r.core he.le Ω) : H) = 0 ∧ (S.bar i (r.core he.le Ω) : H) = 0
  rw [e,(S.vacuum Ω hΩ i).1,(S.vacuum Ω hΩ i).2]
  exact ⟨rfl,rfl⟩

end XuGap
