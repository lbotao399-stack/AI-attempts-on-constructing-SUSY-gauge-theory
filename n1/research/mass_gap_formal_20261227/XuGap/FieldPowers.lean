import XuGap.PhysicalPoint

/-!
# Polynomial powers of physical field components

Each subspace fixes parity as well as the power. The square-root
cost of an odd variation is taken on the same physical energy cut.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

def MultipletChart.power (C : MultipletChart Z F) (p : Bool) (j : ℝ) : Submodule ℂ V where
  carrier := {s | C.HasParity p s ∧ ∃ K : ℝ, ∀ E : ℝ, 0 < E → E ≤ 1 →
    ‖C.full s E‖ ≤ K * E^j}
  zero_mem' := by
    refine ⟨⟨fun _ => by simp,fun _ _ => by simp⟩,0,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨a,K,b⟩ ⟨g,L,h⟩
    refine ⟨a.add g,K+L,fun E he hu => ?_⟩
    rw [map_add,Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (b E he hu) (h E he hu))
  smul_mem' := by
    rintro c x ⟨a,K,b⟩
    refine ⟨a.scale c,‖c‖*K,fun E he hu => ?_⟩
    rw [map_smul,Pi.smul_apply,norm_smul c (C.full x E),mul_assoc]
    exact mul_le_mul_of_nonneg_left (b E he hu) (norm_nonneg _)

theorem MultipletChart.power_iff (hj : 0 ≤ j) :
    s ∈ C.power p j ↔ LowComponent C p s j :=
  ⟨fun a => ⟨a.1,hj,a.2⟩,fun h => ⟨h.parity,h.low⟩⟩

theorem MultipletChart.varied_power (a : s ∈ C.power p j) (b : C.HasParity (!p) f)
    (Q : ℝ → H →L[ℂ] H)
    (act : ∀ E, 0 < E → C.full f E = bandAct (Q E) p (C.full s E))
    (q : ∀ E, 0 < E → ‖Q E‖ ≤ 2*Real.sqrt E) :
    f ∈ C.power (!p) (j+1/2) := by
  obtain ⟨K,h⟩ := a.2
  refine ⟨b,4*K,fun E he hu => ?_⟩
  rw [act E he]
  refine (bandAct_bound (q E he) p (h E he hu)).trans_eq ?_
  rw [Real.rpow_add he,Real.sqrt_eq_rpow]
  ring

theorem MultipletChart.Q_power (a : s ∈ C.power p j) (i : Fin 2) :
    F.Q i s ∈ C.power (!p) (j+1/2) :=
  MultipletChart.varied_power a (a.1.Q i) (Z.fields.susy.bandQ Z.energy i)
    (fun _ he => C.Q_action a.1.1 i he.le)
    (fun _ he => (Z.jointInterior.charge_actions _ Z.ground_energy i he).1.1)

theorem MultipletChart.bar_power (a : s ∈ C.power p j) (i : Fin 2) :
    F.bar i s ∈ C.power (!p) (j+1/2) :=
  MultipletChart.varied_power a (a.1.bar i) (Z.fields.susy.bandBar Z.energy i)
    (fun _ he => C.bar_action a.1.1 i he.le)
    (fun _ he => (Z.jointInterior.charge_actions _ Z.ground_energy i he).2.1)

theorem MultipletChart.deriv_power (a : s ∈ C.power p j) (i k : Fin 2) :
    F.deriv i k s ∈ C.power p (j+1) := by
  have d := (C.power (!(!p)) (j+1/2+1/2)).add_mem
    (MultipletChart.bar_power (MultipletChart.Q_power a i) k)
    (MultipletChart.Q_power (MultipletChart.bar_power a k) i)
  rw [F.mixed,Bool.not_not,show j+1/2+1/2 = j+1 by ring] at d
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
    (C.power p (j+1)).smul_mem ((2:ℂ)⁻¹) d

#print axioms XuGap.MultipletChart.power_iff
#print axioms XuGap.MultipletChart.varied_power
#print axioms XuGap.MultipletChart.Q_power
#print axioms XuGap.MultipletChart.bar_power
#print axioms XuGap.MultipletChart.deriv_power

end XuGap
