-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonEnergyResponse
import YM.Wilson.Symmetry

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson MeasureTheory ProbabilityTheory

private theorem faces_transitive {n : Side} (p q : Face (Per n)) :
    ∃ (s : Signed) (t : Site n), Face.send s t p = q := by
  let u := Equiv.swap p.2.val.1 q.2.val.1
  let v := Equiv.swap (u p.2.val.2) q.2.val.2
  let s : Signed := ⟨u.trans v,fun _ => false⟩
  have fst : u p.2.val.1 = q.2.val.1 := Equiv.swap_apply_left ..
  have distinct : q.2.val.1 ≠ u p.2.val.2 := by
    rw [← fst]; exact u.injective.ne p.2.property.ne
  have left : s.perm p.2.val.1 = q.2.val.1 := by
    change v (u p.2.val.1) = _
    rw [fst]; exact Equiv.swap_apply_of_ne_of_ne distinct q.2.property.ne
  have right : s.perm p.2.val.2 = q.2.val.2 := Equiv.swap_apply_left ..
  refine ⟨s,q.1-s.act p.1,Prod.ext ?_ (Subtype.ext ?_)⟩
  · change Face.lower p s (q.1-s.act p.1) = q.1
    simp only [Face.lower,atFace,Step.rotate,posDir,s,Bool.false_xor,Bool.false_eq_true,
      ↓reduceIte,add_zero,affine]; abel
  · change (min (s.perm p.2.val.1) (s.perm p.2.val.2),max (s.perm p.2.val.1) (s.perm p.2.val.2)) = q.2.val
    rw [left,right,min_eq_left q.2.property.le,max_eq_right q.2.property.le]

private theorem card_faces (n : Side) : Fintype.card (Face (Per n)) = 6*n.val^4 := by
  rw [Fintype.card_prod,show Fintype.card PlaqAxes=6 by decide]
  simp [Four,Per,Axis,mul_comm]

/-- At a fixed side, every positive plaquette has the same mean action.  The
    source includes six coordinate planes and exactly n^4 sites. -/
theorem wilson_mean_single_face (G : Gauge) (n : Side) (β : ℝ) (p : Face (Per n)) :
    (∫ U, G.price (faceValue U p) ∂law G n β) = (∫ U, energy U ∂law G n β)/(6*(n.val:ℝ)^4) := by
  let e (q : Face (Per n)) (U : Config G n) := G.price (faceValue U q)
  have ce (q) : Continuous (e q) := G.continuous_price.comp (continuous_travel _ _)
  have equal (q : Face (Per n)) : (∫ U, e q U ∂law G n β) = ∫ U, e p U ∂law G n β := by
    obtain ⟨s,t,move⟩ := faces_transitive p q
    have pv := law_pull (G:=G) β s t
    have transport (U : Config G n) : e p (pull s t U) = e q U :=
      (Face.send_price U p s t G.price G.price_inv (fun x g => G.price_conj g x)).trans (by rw [move])
    have changeMeasure := integral_map (μ:=law G n β) (φ:=pull s t (K:=G.El)) (f:=e p)
      pv.aemeasurable (by rw [pv.map_eq]; exact (ce p).aestronglyMeasurable)
    rw [pv.map_eq] at changeMeasure
    simpa only [transport] using changeMeasure.symm
  have all : (∫ U, energy U ∂law G n β) = (6*(n.val:ℝ)^4)*(∫ U, e p U ∂law G n β) := by
    change (∫ U, ∑ q, e q U ∂law G n β) = _
    rw [integral_finsetSum _ (fun q _ => continuous_integrable β (ce q))]
    simp only [equal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_faces,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
  have side : (0:ℝ) < n.val := by exact_mod_cast n.property
  rw [all,mul_div_cancel_left₀ _ (by positivity)]

/-- A single face carries one equal share of the derivative of the total
    mean energy. Its slope involves the variance of the total energy. -/
theorem wilson_single_face_response (G : Gauge) (n : Side) (β : ℝ) (p : Face (Per n)) :
    HasDerivAt (fun t => ∫ U, G.price (faceValue U p) ∂law G n t)
      (-variance energy (law G n β)/(6*(n.val:ℝ)^4)) β := by
  simp_rw [wilson_mean_single_face]
  exact (wilson_energy_response G n β).2.div_const _

end OctoberRecovery
#print axioms OctoberRecovery.wilson_mean_single_face
#print axioms OctoberRecovery.wilson_single_face_response
