import ChargeLimit.SealForest

/-! The support of the true plaquette product confines all free links in the rooted slice. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

lemma Profile.ordered (h : Profile η c) (hp : wilsonWeight 0 c U ≠ 0)
    (x : Paper.Lattice (N*2)) {i j : Fin 4} (hij : i < j) :
    chord (Forest.loop U x i j) ≤ η := by
  rw [Laplace.weight_eq 0 h.valid,zero_mul,Real.exp_zero,one_mul] at hp
  have he : (x,i,j) ∈ faces N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
  have hh : c (Force.loop (x,i,j) U) ≠ 0 := Finset.prod_ne_zero_iff.mp hp (x,i,j) he
  exact h.support (Force.loop (x,i,j) U) hh

lemma Profile.loops (h : Profile η c) (hη : 0 < η) (hp : wilsonWeight 0 c U ≠ 0) :
    SmallLoops η U := by
  intro x i j
  rcases lt_trichotomy i j with he|he|he
  · exact h.ordered hp x he
  · subst j
    rw [Forest.loop,mul_inv_cancel,Forest.su.unit]
    exact hη.le
  rw [Forest.loop_swap U x j i,Forest.su.inv]
  exact h.ordered hp x he

lemma Profile.links (h : Profile η c) (hη : 0 < η) (hv : SmallLinks η V)
    (hp : Laplace.prefactor c V G ≠ 0) (e : Free N) : chord (G e) ≤ 25 * η := by
  have ht := (h.loops hη (U:=fill V G) hp).links hη (TreeHaar.fixed _ _)
    (by rwa [TreeHaar.product])
  rw [← TreeHaar.free V G e]
  exact ht _

lemma Profile.integrand (h : Profile η c) (hη : 0 < η) (hv : SmallLinks η V)
    (hi : Laplace.integrand β c V G ≠ 0) (e : Free N) : chord (G e) ≤ 25 * η :=
  h.links hη hv (left_ne_zero_of_mul hi) e

end ChargeLimit.BoxLaw
