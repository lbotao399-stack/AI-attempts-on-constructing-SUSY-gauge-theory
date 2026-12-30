import LapClaim

/-!
# A strongly continuous boost group from local positive Euclidean rotation curves
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type}

structure Curves (r : ℝ) (f : ι → ℝ → H) : Prop where
  pos : 0 < r
  dense : Dense (Submodule.span ℂ (range (fun i => f i 0)) : Set H)
  regular (i : ι) : ContinuousOn (f i) (Icc (-r) r)
  pair (i j : ι) : ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, ∀ c ∈ Icc (-r) r, ∀ d ∈ Icc (-r) r,
    a+b = c+d → ⟪f i a,f j b⟫_ℂ = ⟪f i c,f j d⟫_ℂ

def Tube (s : ℝ) : Set ℂ := {z | |z.re| < s}

def Develops (r : ℝ) (f : ι → ℝ → H) (V : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ v, V 0 v = v) ∧ (∀ s t v, V (s+t) v = V s (V t v)) ∧
  (∀ v, Continuous (fun t => V t v)) ∧
  ∀ i, ∃ F : ℂ → H, DifferentiableOn ℂ F (Tube (r/32)) ∧
    (∀ x : ℝ, |x| < r/32 → F x = f i x) ∧
    ∀ z ∈ Tube (r/32), ∀ t : ℝ, F (z - (t:ℂ)*I) = V t (F z)

def GroupClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {r : ℝ} {f : ι → ℝ → H}, Curves r f → ∃! V, Develops r f V

structure Subdivision {G : Type} [Monoid G] (s : ℝ) (u : ℝ → G) : Prop where
  pos : 0 < s
  zero : u 0 = 1
  add (a b : ℝ) : |a| < s → |b| < s → |a+b| < s → u (a+b) = u a * u b

def SubdivisionClaim : Prop :=
  ∀ {G : Type} [Monoid G] {s : ℝ} {u : ℝ → G}, Subdivision s u →
    ∃! v : ℝ → G, v 0 = 1 ∧ (∀ a b, v (a+b) = v a * v b) ∧
      ∀ a, |a| < s → v a = u a

#print axioms VirtualRotation.Curves
#print axioms VirtualRotation.Tube
#print axioms VirtualRotation.Develops
#print axioms VirtualRotation.GroupClaim
#print axioms VirtualRotation.Subdivision
#print axioms VirtualRotation.SubdivisionClaim
end VirtualRotation
