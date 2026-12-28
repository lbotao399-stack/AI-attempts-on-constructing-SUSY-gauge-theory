import CapErrors

/-!
# Angular control by continuity of the primitive coefficients along one family of arcs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

variable {I : Type} {p : Bool} {f : SphereArc → I → ℝ → ℝ → Op H}

def ArcWilson.continuous_reading (U : ArcWilson C l p f)
    (a : Momentum → SphereArc) (x : I) : Prop :=
  ∀ (j : BandTest H) (i : Fin U.n),
    ContinuousOn (fun w => band_eval C l j (U.v (a w) x i)) upper_cap

theorem ArcWilson.cap (U : ArcWilson C l p f) {a : Momentum → SphereArc} {x : I}
    (h : U.continuous_reading a x) (j : BandTest H) :
    cap_profile (fun t w => j.probe p (f (a w) x j.d t)) := by
  have b := cap_profile.sum Finset.univ
    (fun i => cap_profile.product (h j i) (U.c i))
  exact b.error (fun w _ => U.reading (a w) x j)

variable (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z))

def regular_arcs (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z)) : Prop :=
  ∃ (o : Momentum) (a : Momentum → SphereArc),
    (∀ w ∈ upper_cap, (a w).w 0 = o ∧ (a w).w 1 = w) ∧
    N.continuous_reading a z ∧ M.continuous_reading a ()

def ordered_test (C : MultipletChart Z₀ F) (φ : V) (z : Z)
    (j : BandTest H) (t : ℝ) (w : Momentum) : ℂ :=
  j.probe true (separated_mixed C (F.rayCurrent (components (bar z))) φ
    (ordered_coordinates t w) j.d)

variable [MeasurableSpace L] {B : SpinKinematics Z₀.action} (T : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

include T in
theorem ordered_profile (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (r : regular_arcs N M) (j : BandTest H) :
    cap_profile (ordered_test C φ z j) := by
  obtain ⟨o,a,ends,n,b⟩ := r
  have hn := N.cap n (j.along J z)
  have hm := M.cap b (j.charge Z₀ (components (perp z)))
  have base := cap_profile.constant (fun t => ordered_test C φ z j t o)
  refine ((hn.add hm).add base).congr ?_
  intro w hw
  filter_upwards with t
  change arc_N_read C φ (a w) (j.along J z) t z +
      arc_M_read C R φ z (a w) (j.charge Z₀ (components (perp z))) t +
        ordered_test C φ z j t o = _
  rw [← arc_test (P := P) T q same h hz,arc_U_read,SphereArc.point,SphereArc.point,
    (ends w hw).1,(ends w hw).2,map_sub]
  exact sub_add_cancel _ _

omit [MeasurableSpace L] in
theorem local_profile (W : ∀ i, DescendantWord C φ l (components z) i)
    (m : finite_modes D W) (j : BandTest H) :
    cap_profile (fun t w => polar_test C l j (polar_series W t w)) := by
  have hc : ContinuousOn D.ev upper_cap :=
    D.regular.mono fun w hw => by simpa [Metric.mem_sphere] using hw.1
  have b : cap_profile (fun t w => polar_test C l j
      (D.sample (polar_difference W t) (D.ev w))) := by
    refine ⟨A,inferInstance,inferInstance,inferInstance,D.ev,
      fun t => (polar_test C l j).comp (D.sample (polar_difference W t)),hc,?_⟩
    intro w _
    simp only [LinearMap.comp_apply,sub_self]
    exact tendsto_const_nhds
  refine ((cap_profile.constant (fun t => polar_test C l j (polar_average W t))).add b).congr ?_
  intro w hw
  filter_upwards [polar_recovery W m] with t ht
  rw [ht w hw.1,map_add]

#print axioms XuGap.EnergyUnits.ArcWilson.cap
#print axioms XuGap.EnergyUnits.ordered_profile
#print axioms XuGap.EnergyUnits.local_profile

end EnergyUnits
end XuGap
