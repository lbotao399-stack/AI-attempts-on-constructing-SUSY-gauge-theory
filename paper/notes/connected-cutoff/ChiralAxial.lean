import ChiralGrowth
import MassLeading

/-! In an axial sector of prescribed sign, vary only the opposite chirality.
The field tilt uses m² on that chirality and 1 on the other. -/
namespace Paper.Occupied
open Matrix Complex Function
noncomputable section
variable {N : ℕ+}

private def axialPower (b : Bool) (p : (Lattice N × Bool) × Fin 3) : ℕ :=
  if p.1.2 = b then 2 else 0

private theorem axial_colour_pair (b : Bool) (p : (Lattice N × Bool) × Fin 3) (α : ℝ) :
    subst (siteRotation α) (colourPair p) =
      Complex.exp (I * α * (2 * (if b then -1 else 1 : ℂ) * (1 - axialPower b p))) •
        colourPair p := by
  change subst _ (gen (colourLeft p) * gen (colourRight p)) =
    _ • (gen (colourLeft p) * gen (colourRight p))
  rw [axial_site,map_mul,subst_diagonal,subst_diagonal,smul_mul_smul_comm,← Complex.exp_add]
  congr 2
  obtain ⟨⟨x,u⟩,a⟩ := p
  cases u <;> cases b <;> norm_num [colourLeft,colourRight,axialPower,chirality] <;> ring

private theorem axial_colour_product (b : Bool) (v : List ((Lattice N × Bool) × Fin 3))
    (α : ℝ) :
    subst (siteRotation α) (v.map colourPair).prod =
      Complex.exp (I * α * (2 * (if b then -1 else 1 : ℂ) *
        ((v.length:ℂ) - (v.map (axialPower b)).sum))) • (v.map colourPair).prod := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons,List.prod_cons,map_mul,axial_colour_pair b p,ih,smul_mul_smul_comm,
      ← Complex.exp_add,List.length_cons,List.map_cons,List.sum_cons]
    congr 2
    push_cast
    ring

variable (cut : Lattice N) (U : GaugeField N)
variable (b : Bool) {d : ℕ}

private theorem axial_colour_length (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d)
    (v : List ((Lattice N × Bool) × Fin 3)) (hv : chiralMass cut U 0 v ≠ 0) :
    d + (v.map (axialPower b)).sum = v.length := by
  have h : fiber cut U (v.map colourPair).prod ≠ 0 := by
    intro e
    apply hv
    rw [chiralMass,chiralPair_zero,mul_one,e,zero_div,Complex.zero_re]
  have he := axial_character cut U hu _ _ (axial_colour_product b v) h
  rw [hi] at he
  have hu' : 2 * (if b then -1 else 1 : ℂ) ≠ 0 := by split <;> norm_num
  have hh := eq_sub_iff_add_eq.mp (mul_left_cancel₀ hu' he)
  exact_mod_cast hh

private def weightedSource {ι : Type} (x : ι → ℝ) (m : ℝ) (k : ι → ℕ) : ι → ℝ :=
  fun i => x i * m ^ k i

private theorem weighted_update {ι : Type} [DecidableEq ι] (x : ι → ℝ) (m : ℝ)
    (k : ι → ℕ) (i : ι) (t : ℝ) :
    weightedSource (update x i t) m k = update (weightedSource x m k) i (t*m^k i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [weightedSource]
  · simp [weightedSource,h]

private theorem chiralMass_weighted (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d)
    (m : ℝ) (x : (Lattice N × Bool) × Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (v : List ((Lattice N × Bool) × Fin 3)) :
    chiralMass cut U (weightedSource x m (axialPower b)) v *
        m^(d + (v.map (axialPower b)).sum) =
      chiralMass cut U (weightedSource x m (fun _ => 1)) v * m^v.length := by
  refine chiral_source_induction (fun y => ∀ w : List ((Lattice N × Bool) × Fin 3),
    chiralMass cut U (weightedSource y m (axialPower b)) w *
        m^(d + (w.map (axialPower b)).sum) =
      chiralMass cut U (weightedSource y m (fun _ => 1)) w * m^w.length) ?_ ?_ x hx v
  · intro w
    have hz (k : (Lattice N × Bool) × Fin 3 → ℕ) : weightedSource 0 m k = 0 := by
      funext i; simp [weightedSource]
    rw [hz,hz]
    by_cases he : chiralMass cut U 0 w = 0
    · rw [he,zero_mul,zero_mul]
    · rw [axial_colour_length cut U b hu hi w he]
  · intro y p t _ ih w
    have h := ih w
    have hk := ih (p::w)
    simp only [weighted_update,zero_mul] at h hk ⊢
    rw [chiralMass_update,chiralMass_update cut U _ w p (t * m^1),add_mul,add_mul,h]
    rw [List.map_cons,List.sum_cons,List.length_cons,pow_succ,
      show d + (axialPower b p + (w.map (axialPower b)).sum) =
        d + (w.map (axialPower b)).sum + axialPower b p by omega,
      pow_add _ _ (axialPower b p)] at hk
    linear_combination t * hk

theorem chiralMass_uniform (hu : Regular U) (m : ℝ) (hm : m < 1) :
    chiralMass cut U (fun _ => m) [] = (massPoly cut U).eval m := by
  have he : chiralSource (N:=N) (fun _ => m) = (m:ℂ) • onSpin chargeConj := by
    ext i j
    rw [chiralSource,pairedSource,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
      charge_pairing,mul_comm]
  rw [chiralMass,chiralPair,List.map_nil,List.prod_nil,mul_one,mul_one,he,
    sigma_mass cut U hu m hm,mul_div_cancel_left₀ _ sigmaConstant_ne,Complex.ofReal_re]

theorem chiralMass_axial (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d)
    (m : ℝ) (hm : m < 1) :
    (massPoly cut U).eval m = m^d * chiralMass cut U (fun p => if p.1.2 = b then m^2 else 1) [] := by
  have he := chiralMass_weighted cut U b hu hi m (fun _ => 1) (by simp) []
  have hu' : weightedSource (fun _ : (Lattice N × Bool) × Fin 3 => 1) m (fun _ => 1) =
      fun _ => m := by funext i; simp [weightedSource]
  have hv : weightedSource (fun _ => 1) m (axialPower (N:=N) b) =
      fun p => if p.1.2 = b then m^2 else 1 := by
    funext p
    by_cases hp : p.1.2 = b <;> simp [weightedSource,axialPower,hp]
  rw [hu',hv,chiralMass_uniform cut U hu m hm,List.length_nil,List.map_nil,List.sum_nil,
    Nat.add_zero,pow_zero,mul_one,mul_comm] at he
  exact he.symm

end
end Paper.Occupied
