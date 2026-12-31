import HspCenter
import HspFatou

/-!
# Variance controlled by a damped four-field reading in the mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem bound (h : Fields T) (d : Decomposes D) (u : Approx D v w) (f : Test) (m : UnitMass f) :
    Moment D (fun a => ⟪((D.F a).Ω : (D.F a).H),w a⟫_ℂ) ⟪(T.Ω : T.H),v⟫_ℂ
      (‖Band.smear T.U f (v - ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H))‖ ^ 2) := by
  let c := ⟪(T.Ω : T.H),v⟫_ℂ
  obtain ⟨i,e⟩ := pair_limit h d.average (good_fields d) vacuum_approx u
  refine ⟨i,e,?_⟩
  obtain ⟨X,p,r,s⟩ := remove_mean u c
  have a := fun n => smear_sq h d (p n) f
  let g := fun x => ‖Band.smear (D.F x).U f (w x - c • ((D.F x).Ω : (D.F x).H))‖ ^ 2
  refine second_bound (g := g)
    (fun n x => ‖Band.smear (D.F x).U f (pkt (D.F x) (X n))‖ ^ 2)
    (sq_nonneg _) ((continuous_pow 2).comp_aestronglyMeasurable (i.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := c))).norm)
    (Eventually.of_forall fun _ => sq_nonneg _) ?_ (fun n => (a n).1)
    (fun _ => Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_
  · filter_upwards [good_fields d] with x hx
    let b := ((D.F x).Ω : (D.F x).H)
    have k : ‖b‖ = 1 := hx.vacuum_norm
    have j : ⟪b,b⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,k];simp
    have t := norm_inner_le_norm (𝕜 := ℂ) b (Band.smear (D.F x).U f (w x - c • b))
    rw [same_mean hx _ m,inner_sub_right,inner_smul_right,j,mul_one,k,one_mul] at t
    exact pow_le_pow_left₀ (norm_nonneg _) t 2
  · filter_upwards [s] with x hx
    exact (((Band.smear (D.F x).U f).continuous.tendsto _).comp hx).norm.pow 2
  · refine ((((Band.smear T.U f).continuous.tendsto _).comp r).norm.pow 2).congr ?_
    exact fun n => (a n).2.symm

theorem vacuum : VacuumClaim := by
  intro T D h d v w u f m
  exact bound h d (ReconstructedSectors.approximate u) f m

#print axioms SectorMoments.bound
#print axioms SectorMoments.vacuum
end SectorMoments
