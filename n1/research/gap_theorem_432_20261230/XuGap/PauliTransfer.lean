import XuGap.ChartOrbit

/-!
# A reflected band with its own physical translation action

Reflecting the actual finite frequencies keeps the same factor four
in the support bound and the same norm bound at every stage.
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {e : ℝ} {A : Momentum → Y}

theorem offset_reflect (k x : Momentum) :
    offsetPhase (pauliFlip k) x = offsetPhase k (pauliFlip x) := by
  have h := pauliFlip.inner_map_map (pauliFlip x) k
  rw [pauliFlip_twice] at h
  rw [offsetPhase,offsetPhase,h]

def FiniteWaves.reflect (a : FiniteWaves Momentum Y) : FiniteWaves Momentum Y :=
  ⟨a.size,fun n i => pauliFlip (a.freq n i),a.coeff⟩

theorem FiniteWaves.reflect_eval (a : FiniteWaves Momentum Y) (n : ℕ) (x : Momentum) :
    a.reflect.eval n (fun k => offsetPhase k x) =
    a.eval n (fun k => offsetPhase k (pauliFlip x)) := by
  simp only [FiniteWaves.eval,FiniteWaves.reflect,offset_reflect]

def TransferBand.reflect (a : TransferBand e A) : TransferBand e (fun x => A (pauliFlip x)) where
  waves := a.waves.reflect
  size n i := by
    change ‖pauliFlip _‖ ≤ _
    rw [pauliFlip.norm_map]
    exact a.size n i
  M := a.M
  bounded n x := by
    rw [FiniteWaves.reflect_eval]
    exact a.bounded n _
  limit x := by
    simp_rw [FiniteWaves.reflect_eval]
    exact a.limit _
  shift x := a.shift (pauliFlip x)
  norm x := a.norm _
  cov x y := by rw [map_add]; exact a.cov _ _

-- Unfold Carries as in ShellTranslations.agrees.outer to avoid assuming completeness.
theorem ShellTranslations.Carries.reflect {P : ℝ → H →L[ℂ] H} {Ω : H}
    {T : ShellTranslations P Ω} {A : ℝ → H →L[ℂ] H}
    (h : ∀ e, 0 < e → e ≤ 1/8 → RegularBand (fun x => T.shift e x (A e)) ∧
      ∃ U : TransferBand e (fun x => T.shift e x (A e)), U.shift = T.shift e) :
    ∀ e, 0 < e → e ≤ 1/8 → RegularBand (fun x => T.reflect.shift e x (A e)) ∧
      ∃ U : TransferBand e (fun x => T.reflect.shift e x (A e)), U.shift = T.reflect.shift e := by
  intro e he hu
  obtain ⟨_,B,hB⟩ := h e he hu
  exact ⟨T.reflect.regular _ _,B.reflect,by
    funext x
    exact congrFun hB (pauliFlip x)⟩

variable [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

theorem MultipletChart.left_band (C : MultipletChart Z F) (u : WeylPair) :
    Z.shell.reflect.Carries (Z.shell.reflect.orbit C.secondary u) :=
  ShellTranslations.Carries.reflect (T := Z.shell) (A := onRay C.secondary u)
    (Z.shell_agrees.outer (A := onRay C.secondary u) (fun e _ _ =>
      C.current_in_band _ _ u e)).1

end XuGap
