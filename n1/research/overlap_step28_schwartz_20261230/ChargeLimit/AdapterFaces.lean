import ChargeLimit.AdapterGenerator
import ChargeLimit.ForceSquare
import ChargeLimit.ForceSine

/-! The two collinear fine half-links cannot occur in a common active square. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

open scoped Matrix.Norms.L2Operator
open Force (Face visits incident loop moving tr)
variable {p : Face N} {e : Edge (N*2)}

lemma base (h : p ∈ incident e) : p.1 e.2 = e.1 e.2 := by
  rw [Force.roster,Finset.mem_image] at h
  obtain ⟨q,_,rfl⟩ := h
  cases hr : q.2 <;> simp [Force.square,hr,unitStep,Pi.single_eq_of_ne q.1.property.symm]
  exact sub_zero _

theorem disjoint (x : Lattice N) (i : Fin 4)
    (h : p ∈ incident (spot true (coarse true x i))) :
    ¬visits p (spot false (coarse false x i)) := by
  intro k
  have hm := base (Force.hit_iff.mpr ⟨(Force.hit_iff.mp h).1,k⟩)
  rw [Equation.incoming] at h
  have he : (fineSite x - unitStep i : Paper.Lattice (N*2)) i = fineSite x i := (base h).symm.trans hm
  apply Force.back (fineSite x) i
  funext j
  by_cases hj : j = i
  · subst j; exact he
  simp [unitStep,hj]
  exact sub_zero _

lemma flat (p : Face N) : loop p 1 = 1 := by simp [loop,plaquette]

/-- At a trivial plaquette, any single active edge gives the same real trace. -/
theorem circle (h : p ∈ incident e) (h₀ : loop p U = 1)
    (r : Bool) (a : Fin 3) (t : ℝ) :
    tr (loop p (turn r e a t U)) = 2 * Real.cos t := by
  obtain ⟨d,hd,he⟩ := Force.sine (moving h r a U)
  have hz : d = 0 := by
    simp [h₀,Force.chord] at hd
    exact hd
  simpa [h₀,hz,Force.wave,tr,mul_comm] using he t

end ChargeLimit.Adapter
