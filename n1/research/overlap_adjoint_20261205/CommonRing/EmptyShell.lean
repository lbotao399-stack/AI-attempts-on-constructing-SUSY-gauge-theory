import CommonRing.Equator
import CommonRing.HeatPair
import XuGap.CompactScale
import XuGap.NativeOriginalB7WilsonRegroupIdentity947

/-! Identify the scalar channel by the empty separated word on the two open hemispheres. Equal time is a consequence. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {s : V} (sc : PointScalar F s)
    {I : Type} (sep : Separated I V) (L : I → ℝ → SpherePair V)
local notation "Ω" => Z.fields.vacuum

def shellDistance (t : ℝ) (ω : UnitSphere₃) := Real.exp (-t) * |ω.val 0| / 2

theorem shellDistance_pos (t : ℝ) (ω : UnitSphere₃) (h : ω.val 0 ≠ 0) :
    0 < shellDistance t ω := by
  unfold shellDistance
  exact half_pos (mul_pos (Real.exp_pos _) (abs_pos.mpr h))

def earlierMinusLater (t : ℝ) (ω : UnitSphere₃) : Spatial :=
  (if 0 < ω.val 0 then -Real.exp (-t) else Real.exp (-t)) • spatialPart ω.val

def EmptyShell (s : V) : Prop :=
  ∃ i, sep.eval i = C.mean ∧ ∀ᶠ t in atTop, ∀ ω : UnitSphere₃, ∀ h : ω.val 0 ≠ 0,
    L i t s s ω =
      ⟪(Ω:H),heatInsert (Z.fields.form (C.label false s)) (shellDistance_pos t ω h)
        (J.U (0,earlierMinusLater t ω)
          (heatInsert (Z.fields.form (C.label false s)) (shellDistance_pos t ω h) Ω))⟫_ℂ

variable {C sep L} {α : Type} {G : SphereFlows α}
    {ρ : SphereLaw} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A : AngleModes ρ G E} {O : WilsonTable E V}

include sc in
omit [FiniteDimensional ℂ E] in
theorem empty_shell_read (h : EmptyShell C sep L s) (ρ : SphereLaw) :
    ∃ i, sep.eval i = C.mean ∧ ∀ᶠ t in atTop, ρ.meanTest L s () i t = (C.mean s)^2 := by
  obtain ⟨i,hi,hh⟩ := h
  refine ⟨i,hi,?_⟩
  filter_upwards [hh] with t ht
  have hc : ∀ ω, L i t s s ω = (C.mean s)^2 :=
    through_equator _ _ (fun ω hw => (ht ω hw).trans
      (chiral_heat C sc (shellDistance_pos _ _ hw) (shellDistance_pos _ _ hw) _))
  letI := ρ.prob
  rw [SphereLaw.scalar_mean]
  simp_rw [hc]
  simp

include sc in
theorem collision_mean (h : EmptyShell C sep L s)
    (weak : O.weak A sep L s s) (c : FinitePart) :
    C.mean (O.collision c s) = (C.mean s)^2 := by
  obtain ⟨i,hi,hh⟩ := empty_shell_read sc h ρ
  have hw := weak.scalar.rem () i
  have ht : Tendsto (fun t => sep.eval i (O.value s s (1,0) t)) atTop
      (𝓝 ((C.mean s)^2)) := by
    have h0 : Tendsto (ρ.meanTest L s () i) atTop (𝓝 ((C.mean s)^2)) :=
      tendsto_const_nhds.congr' (hh.mono fun _ ht => ht.symm)
    simpa only [WilsonTable.weak.scalar,WilsonTable.value,map_sum,map_smul,
      sub_sub_cancel,sub_zero] using h0.sub hw
  rw [← hi,nativeWilsonCollision_read,hi]
  exact c.limit (by rwa [hi] at ht)

#print axioms XuGap.NativeSchwartz.shellDistance
#print axioms XuGap.NativeSchwartz.shellDistance_pos
#print axioms XuGap.NativeSchwartz.earlierMinusLater
#print axioms XuGap.NativeSchwartz.EmptyShell
#print axioms XuGap.NativeSchwartz.empty_shell_read
#print axioms XuGap.NativeSchwartz.collision_mean
end XuGap.NativeSchwartz
