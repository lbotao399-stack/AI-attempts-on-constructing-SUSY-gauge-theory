import OrderedMass.Factors
import OrderedMass.HalfPower

/-! A label prescription independent of the other positions gives a simultaneous ordered insertion. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}

structure Path {tr : Trajectory} (R : Renormalization tr) (z : Subtraction) (D : Notes tr)
    (i N : ℕ) (V : Finset Label) where
  factor : Mark → ℂ → Config (tr.size i N) → Obs (tr.size i N)
  regular : ∀ p : Mark, p.1 ∈ V → factor p ∈ mix (tr.size i N) 2
  reference : ∀ p : Mark, p.1 ∈ V → factor p 0 = operator D.R D.z i N p
  actual : ∀ p : Mark, p.1 ∈ V → factor p 1 = operator R z i N p

def Path.run (h : Path R z D i N 𝓥) (w : Word) :
    ℂ → Config (tr.size i N) → Obs (tr.size i N) := (w.map h.factor).prod

theorem Path.valid (h : Path R z D i N 𝓥) (hw : ∀ p ∈ w, p.1 ∈ 𝓥) :
    h.run w ∈ mix (tr.size i N) 2 := by
  refine mixed_prod _ ?_
  intro A hA
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hA
  exact h.regular p (hw p hp)

theorem Path.both (h : Path R z D i N 𝓥) (hw : ∀ p ∈ w, p.1 ∈ 𝓥) :
    h.run w 0 = product D.R D.z i N w ∧ h.run w 1 = product R z i N w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p t ih =>
    obtain ⟨h₀,h₁⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have hp := hw p List.mem_cons_self
    simp only [Path.run, product] at h₀ h₁
    simp only [Path.run, product, List.map_cons, List.prod_cons, Pi.mul_apply,
      h.reference p hp, h.actual p hp, h₀, h₁, and_self]

theorem endpoint_term (tr : Trajectory) (R : Renormalization tr) (z : Subtraction)
    (i N : ℕ) (p : Mark) (j : ℤ) (poly : Polynomial ℂ) (h : 2 * tr.m i N < 1) :
    (fun s : ℂ => (poly.eval s * half (tr.m i N) j s) • operator R z i N p)
      ∈ mix (tr.size i N) 2 :=
  half_term (tr.m_nonneg i N) h j poly (operator_good R z i N p)

#print axioms OrderedMass.Path
#print axioms OrderedMass.Path.run
#print axioms OrderedMass.Path.valid
#print axioms OrderedMass.Path.both
#print axioms OrderedMass.endpoint_term

end OrderedMass
end
