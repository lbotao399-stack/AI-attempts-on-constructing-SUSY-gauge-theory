import ChargeLimit.SealPlateau

/-! A sup-norm forest estimate uses a single coarse cell, with no period dependence. -/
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

def SmallLoops (η : ℝ) (U : GaugeField (N*2)) :=
  ∀ x i j, chord (Forest.loop U x i j) ≤ η

def SmallLinks (η : ℝ) (V : GaugeField N) := ∀ e, chord (V e) ≤ η

lemma SmallLoops.price (h : SmallLoops η U) (hη : 0 < η) (x : Lattice N) (i j : Fin 4) :
    Forest.price chord U x i j ≤ 6 * η := by
  have hh : Forest.cell chord U x i j ≤ 16 * η^2 := by
    unfold Forest.cell
    apply (Finset.sum_le_sum (s:=Finset.univ) fun b _ =>
      pow_le_pow_left₀ (Force.chord_nonneg _) (h (Whitney.node x b) i j) 2).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Whitney.sixteen,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith only [Forest.price_sq chord U x i j,hh,sq_nonneg η,hη]

lemma SmallLoops.travel (h : SmallLoops η U) (hη : 0 < η) (x : Lattice N)
    (i : Fin 4) (b : Whitney.Bit) : Forest.travel chord U x i b ≤ 24 * η := by
  unfold Forest.travel
  apply (Finset.sum_le_sum fun j _ => h.price hη x i j).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have he : (Forest.active b).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have ht : ((Forest.active b).card:ℝ) ≤ 4 := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_right ht hη.le]

theorem SmallLoops.links (h : SmallLoops η U) (hη : 0 < η) (hf : Forest.Fixed U)
    (hv : SmallLinks η (fermionLinks U)) : SmallLinks (25*η) U := by
  rintro ⟨y,i⟩
  obtain ⟨⟨x,b⟩,rfl⟩ := (Whitney.cells N).surjective y
  let v := Forest.reference (Forest.coarse U) x b i
  have he : chord v ≤ η := by
    unfold v Forest.reference
    split
    · exact hv (x,i)
    rw [Forest.su.unit]
    exact hη.le
  have ht := (Forest.su.residual_le hf x i b).trans (h.travel hη x i b)
  have hm := Forest.su.mul (U (Whitney.node x b,i) * v⁻¹) v
  rw [inv_mul_cancel_right] at hm
  exact hm.trans ((add_le_add ht he).trans_eq (by ring))

end ChargeLimit.BoxLaw
