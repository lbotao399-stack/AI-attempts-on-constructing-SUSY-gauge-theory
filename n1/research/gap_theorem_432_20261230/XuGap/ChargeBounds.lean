import XuGap.ChargeSpectrum

/-!
# Bounded charge maps and the two orders of a variation, Xu §3

Energy cutoffs are on the ambient Hilbert space, whereas the original
operators act on one dense submodule. The derivative of a field is a
form. Only its bounded block occurs in the norm estimate.
-/

noncomputable section

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H} {G : Module.End ℂ D} {E F : ℝ}

def EnergyCut.core (r : EnergyCut G P) (he : 0 ≤ E) : H →ₗ[ℂ] D :=
  (P E).toLinearMap.codRestrict D (r.domain E he)

theorem EnergyCut.core_fixed (r : EnergyCut G P) (he : 0 ≤ E) (x : H) :
    P E (r.core he x) = (r.core he x : H) := r.idem E he x

theorem EnergyCut.core_contract (r : EnergyCut G P) (he : 0 ≤ E) (x : H) :
    ‖r.core he x‖ ≤ ‖x‖ := by
  change ‖P E x‖ ≤ ‖x‖
  simpa only [one_mul] using (P E).le_of_opNorm_le (r.contract E he) x

theorem Superalgebra.on_cut (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (he : 0 ≤ E) (i : Fin 2) (x : H) :
    ‖S.Q i (r.core he x)‖ ≤ 2 * Real.sqrt E * ‖x‖ ∧
    ‖S.bar i (r.core he x)‖ ≤ 2 * Real.sqrt E * ‖x‖ := by
  have h := S.charge_bound _ i he (r.low E he _ (r.core_fixed he x))
  have hc := mul_le_mul_of_nonneg_left (r.core_contract he x)
    (by positivity : 0 ≤ 2 * Real.sqrt E)
  exact ⟨h.1.trans hc,h.2.trans hc⟩

def Superalgebra.cutQ (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (he : 0 ≤ E) (i : Fin 2) : H →L[ℂ] H :=
  (D.subtype.comp ((S.Q i).comp (r.core he))).mkContinuous (2 * Real.sqrt E)
    (fun x => (S.on_cut r he i x).1)

def Superalgebra.cutBar (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (he : 0 ≤ E) (i : Fin 2) : H →L[ℂ] H :=
  (D.subtype.comp ((S.bar i).comp (r.core he))).mkContinuous (2 * Real.sqrt E)
    (fun x => (S.on_cut r he i x).2)

theorem Superalgebra.op_norm (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (he : 0 ≤ E) (i : Fin 2) :
    ‖S.cutQ r he i‖ ≤ 2 * Real.sqrt E ∧ ‖S.cutBar r he i‖ ≤ 2 * Real.sqrt E := by
  exact ⟨(S.cutQ r he i).opNorm_le_bound (by positivity) fun x => (S.on_cut r he i x).1,
    (S.cutBar r he i).opNorm_le_bound (by positivity) fun x => (S.on_cut r he i x).2⟩

theorem Superalgebra.cut_adjoint [CompleteSpace H] (S : Superalgebra D)
    (r : EnergyCut (S.P 0) P) (he : 0 ≤ E) (i : Fin 2) :
    ContinuousLinearMap.adjoint (S.cutQ r he i) = S.cutBar r he i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hx := (S.preserve r he (r.core_fixed he x) i).2
  have hy := (S.preserve r he (r.core_fixed he y) i).1
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(S.Q i (r.core he y) : H),x⟫_ℂ = ⟪y,(S.bar i (r.core he x) : H)⟫_ℂ
  rw [← hy, ← hx, r.hermitian E he, ← r.hermitian E he y]
  exact S.adj i (r.core he y) (r.core he x)

theorem Superalgebra.cut_mixed (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
    (he : 0 ≤ E) (i j : Fin 2) (x : H) :
    (S.cutQ r he i * S.cutBar r he j + S.cutBar r he j * S.cutQ r he i) x =
    (2 : ℂ) • (bispinor S.P i j (r.core he x) : H) := by
  have hq : r.core he (S.cutQ r he i x) = S.Q i (r.core he x) :=
    Subtype.ext (S.preserve r he (r.core_fixed he x) i).1
  have hb : r.core he (S.cutBar r he j x) = S.bar j (r.core he x) :=
    Subtype.ext (S.preserve r he (r.core_fixed he x) j).2
  change (S.Q i (r.core he (S.cutBar r he j x)) : H) +
    (S.bar j (r.core he (S.cutQ r he i x)) : H) = _
  rw [hq,hb, ← Submodule.coe_add, ← Module.End.mul_apply, ← Module.End.mul_apply,
      ← LinearMap.add_apply, S.mixed, LinearMap.smul_apply, Submodule.coe_smul]

end XuGap
