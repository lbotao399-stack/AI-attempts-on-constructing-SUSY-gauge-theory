import LocalBounds.UnipotentPair
/-! Integrate the two Wirtinger identities on a one-parameter
subgroup by pulling the field back and testing the derivative on
every real line. No topology is needed on the field space. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

theorem Compose.jet_reverse {f : ℂ → ℂ} {a b : ℂ} (d : complexJet f a b) :
    complexJet (fun u => f (-u)) (-a) (-b) := by
  intro r
  simpa only [neg_mul,mul_neg,map_neg] using d (-r)

theorem Compose.jet_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (a b : ι → ℂ)
    (h : ∀ i, complexJet (f i) (a i) (b i)) :
    complexJet (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using jet_const 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using jet_add (h i) ih

theorem Compose.dotted_identity (z : Z) : dottedImage 1 z = z := by
  simp [dottedImage,pullSpinor,spinTranspose,spinorProduct,Matrix.one_apply]

theorem Compose.integrate_curve (h : dottedTangent P X) (add : ∀ u v, P (u+v) = P u * P v)
    (f : Z → V) (d : ∀ z, ∀ l : V →ₗ[ℂ] ℂ,
      complexJet (fun u => l (A (P (-u)) (f (dottedImage (P u) z)))) 0 0)
    (u : ℂ) (z : Z) : A (P u) (f z) = f (dottedImage (P u) z) := by
  have eq : A (P (-u)) (f (dottedImage (P u) z)) = f z := by
    apply separate_linear
    intro l
    let val (s : ℝ) := l (A (P (-(u*s))) (f (dottedImage (P (u*s)) z)))
    have atPoint (t : ℝ) : HasDerivAt val 0 t := by
      let k := l.comp (A (P (-(u*t)))).toLinearMap
      let w := dottedImage (P (u*t)) z
      have a : HasDerivAt (fun s : ℝ =>
          k (A (P (-(u*s))) (f (dottedImage (P (u*s)) w)))) 0 (t-t) := by
        rw [sub_self]
        simpa only [mul_zero,add_zero] using d w k u
      have e : (fun s : ℝ => k (A (P (-(u*((s-t:ℝ):ℂ))))
          (f (dottedImage (P (u*((s-t:ℝ):ℂ))) w)))) = val := by
        funext s
        dsimp only [val,k,w,LinearMap.comp_apply,LinearEquiv.coe_coe]
        rw [← LinearEquiv.mul_apply,← map_mul,← add,← dotted_product,← add,
          Complex.ofReal_sub,show -(u*t) + -(u*((s:ℂ)-t)) = -(u*s) by ring,
          show u*((s:ℂ)-t) + u*t = u*s by ring]
      have da := a.comp_sub_const t t
      rwa [e] at da
    have res := is_const_of_deriv_eq_zero (fun t => (atPoint t).differentiableAt)
      (fun t => (atPoint t).deriv) 1 0
    simpa [val,h.1,dotted_identity] using res
  have r := congrArg (A (P u)) eq
  rw [← LinearEquiv.mul_apply,← map_mul,← add,add_neg_cancel,h.1,map_one] at r
  exact r.symm

theorem Compose.integrate_coefficients (poly : tensorOrbits A) (h : dottedTangent P X)
    (add : ∀ u v, P (u+v) = P u * P v) (swap : ∀ u, flipSpin (P u) = P (conj u))
    {ι : Type} [Fintype ι] (p : ι → Z → ℂ) (v : ι → V) (d : ι → Z → ℂ)
    (change : ∀ i z, complexJet (fun u => p i (dottedImage (P u) z)) 0 (d i z))
    (left : ∀ i, dottedGenerator (flip_orbit poly) h (v i) = 0)
    (right : ∀ z, ∑ i, d i z • v i = dottedGenerator poly h (∑ i, p i z • v i))
    (u : ℂ) (z : Z) :
    A (P u) (∑ i, p i z • v i) = ∑ i, p i (dottedImage (P u) z) • v i := by
  refine integrate_curve h add (fun w => ∑ i, p i w • v i) ?_ u z
  intro w l
  have each (i : ι) : complexJet
      (fun s => p i (dottedImage (P s) w) * l (A (P (-s)) (v i))) 0
      (l (d i w • v i - p i w • dottedGenerator poly h (v i))) := by
    have e := jet_mul (change i w) (jet_reverse (orbit_columns poly h swap (v i) l))
    simpa [left,h.1,dotted_identity,sub_eq_add_neg] using e
  have result := jet_sum Finset.univ
    (fun i s => p i (dottedImage (P s) w) * l (A (P (-s)) (v i)))
    (fun _ => 0) (fun i => l (d i w • v i - p i w • dottedGenerator poly h (v i))) each
  rw [Finset.sum_const_zero,← map_sum,Finset.sum_sub_distrib,right,map_sum] at result
  simp only [map_smul,sub_self,map_zero] at result
  simpa only [map_sum,map_smul,smul_eq_mul] using result

#print axioms XuGap.Compose.jet_reverse
#print axioms XuGap.Compose.jet_sum
#print axioms XuGap.Compose.dotted_identity
#print axioms XuGap.Compose.integrate_curve
#print axioms XuGap.Compose.integrate_coefficients
end XuGap
