import AvPolynomial

/-!
# A finite sum of conjugations that fixes the identity and projects to the commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : GroupPair →* Module.End ℂ V}

def readAt (A : Module.End ℂ V) (x : V) (l : Module.Dual ℂ V) :
    Module.Dual ℂ (Module.End ℂ (Module.End ℂ V)) where
  toFun C := l (C A x)
  map_add' C D := by simp
  map_smul' c C := by simp

theorem conjugate_mul (ρ : GroupPair →* Module.End ℂ V) (g k : GroupPair)
    (L : Module.End ℂ V) (x : V) :
    conjugation ρ (g*k) L x = ρ k⁻¹ (conjugation ρ g L (ρ k x)) := by
  change ρ (g*k)⁻¹ (L (ρ (g*k) x)) = _
  rw [mul_inv_rev,map_mul,map_mul]
  rfl

theorem conjugate_identity (ρ : GroupPair →* Module.End ℂ V) (g : GroupPair) (x : V) :
    conjugation ρ g 1 x = x := by
  change (ρ g⁻¹ * ρ g) x = x
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

def Projects (ρ : GroupPair →* Module.End ℂ V) (C : Module.End ℂ (Module.End ℂ V)) : Prop :=
  (∀ x, C 1 x = x) ∧ ∀ (L : Module.End ℂ V) (k : GroupPair) x, C L (ρ k x) = ρ k (C L x)

theorem mean_projects (h : Regular ρ) {C : Module.End ℂ (Module.End ℂ V)}
    (hc : ∀ l : Module.Dual ℂ (Module.End ℂ (Module.End ℂ V)),
      l C = m (fun g => l (conjugation ρ g))) : Projects ρ C := by
  constructor
  · intro x
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    have a := hc (readAt 1 x l)
    change l (C 1 x) = m (fun g => l (conjugation ρ g 1 x)) at a
    simpa only [conjugate_identity,m_const] using a
  · intro L k x
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    refine GoT.WardLib.UnitaryMean.dense WardProof.UnitaryDense
      (h x (l.comp (C L))) (h (C L x) l) ?_ k
    intro u hu hu'
    have a := hc (readAt L (ρ u x) l)
    have b := hc (readAt L x (l.comp (ρ u)))
    change l (C L (ρ u x)) = m (fun g => l (conjugation ρ g L (ρ u x))) at a
    change l (ρ u (C L x)) = m (fun g => l (ρ u (conjugation ρ g L x))) at b
    change l (C L (ρ u x)) = l (ρ u (C L x))
    rw [a,b,← m_right (fun g => l (ρ u (conjugation ρ g L x))) u hu hu']
    congr 1
    funext g
    rw [conjugate_mul]
    change l _ = l ((ρ u * ρ u⁻¹) _)
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

theorem finite_projection [Module.Finite ℂ V] (h : Regular ρ) :
    ∃ (s : Finset GroupPair) (c : GroupPair → ℂ),
      Projects ρ (∑ g ∈ s, c g • conjugation ρ g) := by
  obtain ⟨s,c,a⟩ := finite_mean (conjugation ρ) (pol_conjugation h)
  exact ⟨s,c,mean_projects h a⟩

#print axioms FrameRotation.readAt
#print axioms FrameRotation.conjugate_mul
#print axioms FrameRotation.conjugate_identity
#print axioms FrameRotation.Projects
#print axioms FrameRotation.mean_projects
#print axioms FrameRotation.finite_projection
end FrameRotation
