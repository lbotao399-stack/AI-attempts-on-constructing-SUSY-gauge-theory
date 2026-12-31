import Paper.LocalWilson
import Paper.FibreTube
import Paper.Support

/-! # Small singular values under the two gauge cutoffs

Four fine tiles contribute to one matter square. The tiles at different
matter sites are disjoint at fixed orientation. See paper/low-modes.md. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.Lattice (Face Per)

/-- The four fine plaquettes based at or next to a matter site. -/
def tile (i j : Fin 4) (q : Lattice N × Bool × Bool) : Lattice (N*2) :=
  fineSite q.1+(if q.2.1 then unitStep i else 0)+(if q.2.2 then unitStep j else 0)

theorem parity (x y : Lattice N) (i : Fin 4) (a b : Bool)
    (h : fineSite x i + (if a then 1 else 0) = fineSite y i + (if b then 1 else 0)) :
    a = b := by
  have r := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
    ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) h
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [fineSite,map_add,map_natCast,map_one,map_zero,Bool.false_eq_true,ite_true,
      ite_false] at r
    push_cast at r
    rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at r
    exact absurd r (by decide)

theorem tile_injective {i j : Fin 4} (h : i ≠ j) :
    Function.Injective (tile (N:=N) i j) := by
  rintro ⟨x,a,b⟩ ⟨y,c,d⟩ t
  have u : a = c := parity x y i a c (by
    have := congrFun t i
    simp [tile,unitStep,apply_ite (fun z : Lattice (N*2) => z i),h] at this
    change (fineSite x i + (if a then 1 else 0) + (if b then 0 else 0)) =
      (fineSite y i + (if c then 1 else 0) + (if d then 0 else 0)) at this
    simp only [ite_self] at this
    rw [add_zero,add_zero] at this
    exact this)
  have v : b = d := parity x y j b d (by
    have := congrFun t j
    simp [tile,unitStep,apply_ite (fun z : Lattice (N*2) => z j),h.symm] at this
    change (fineSite x j + (if a then 0 else 0) + (if b then 1 else 0)) =
      (fineSite y j + (if c then 0 else 0) + (if d then 1 else 0)) at this
    simp only [ite_self] at this
    rw [add_zero,add_zero] at this
    exact this)
  subst c d
  exact congrArg (fun z => (z,a,b)) (site_injective (add_right_cancel (add_right_cancel t)))

theorem tile_sum (U : GaugeField (N*2)) {i j : Fin 4} (h : i < j) :
    ∑ x : Lattice N, ∑ a : Bool, ∑ b : Bool,
      size (plaquette U (tile i j (x,a,b)) i j)^2 ≤ Readings.curvatureSum U := by
  let f := fun q : Lattice N × Bool × Bool =>
    ((tile i j q, ⟨(i,j),h⟩) : Face (Per (N*2)))
  have t : Function.Injective f := fun _ _ e => tile_injective h.ne (congrArg Prod.fst e)
  unfold Readings.curvatureSum
  refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
    (s:=Finset.univ.image f) (fun _ => sq_nonneg _))
  rw [Finset.sum_image t.injOn,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁:=Bool)]
  rfl

theorem tile_cost (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) :
    ‖adjoint (plaquette (fermionLinks U) x i j)-1‖^2 ≤
      16 * ∑ a : Bool, ∑ b : Bool, size (plaquette U (tile i j (x,a,b)) i j)^2 := by
  obtain ⟨a,b,c,d,w⟩ := loop_split U x i j
  have p := adjoint_near (plaquette (fermionLinks U) x i j)
  change _ ≤ 2 * size _ at p
  let f := fun t : Bool × Bool => size (plaquette U (tile i j (x,t)) i j)
  have t : size (plaquette (fermionLinks U) x i j) ≤ ∑ r, f r := by
    rw [w,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,f,tile,Bool.false_eq_true,ite_true,ite_false,add_zero]
    have a₁ := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹*
      (b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)*
      (c*plaquette U (fineSite x) i j*c⁻¹)) (d*plaquette U (fineSite x+unitStep j) i j*d⁻¹)
    have a₂ := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹*
      (b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹))
      (c*plaquette U (fineSite x) i j*c⁻¹)
    have a₃ := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹)
      (b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)
    simp only [size_conj] at a₁ a₂ a₃
    linarith only [a₁,a₂,a₃]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (p.trans (mul_le_mul_of_nonneg_left t (by norm_num))) 2).trans ?_
  have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,nsmul_eq_mul] at g
  rw [mul_pow]
  have t' : ∑ r, f r ^2 =
      ∑ a : Bool, ∑ b : Bool, size (plaquette U (tile i j (x,a,b)) i j)^2 :=
    Fintype.sum_prod_type _
  rw [← t']
  norm_num at g
  linarith only [g]

theorem tile_total (U : GaugeField (N*2)) {i j : Fin 4} (h : i < j) :
    ell (fun x => ‖adjoint (plaquette (fermionLinks U) x i j)-1‖) ≤
      4*Real.sqrt (Readings.curvatureSum U) := by
  have p : 0 ≤ Readings.curvatureSum U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← sq_le_sq₀ (ell_nonneg _) (by positivity),ell_sq,mul_pow,Real.sq_sqrt p]
  refine (Finset.sum_le_sum (fun x _ => tile_cost U x i j)).trans ?_
  rw [← Finset.mul_sum,show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (tile_sum U h) (by norm_num)

/-- Fraction of eigenvalues of D†D at most s², including multiplicities. -/
def fraction (D : FieldOp N) (s : ℝ) : ℝ :=
  (Fintype.card {i // (isHermitian_conjTranspose_mul_self D).eigenvalues i ≤ s^2} : ℝ) /
    (12*N.val^4)

theorem from_squares (cut : Lattice N) (U : GaugeField N) (s : ℝ)
    {e l : ℝ} (b : e ≤ 1/125)
    (p : ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ e)
    (t : ∀ i j : Fin 4, i < j → ell (fun x => ‖adjoint (plaquette U x i j)-1‖) ≤ l) :
    fraction (overlap cut U) s ≤
      72*(15*s^2+1/(N.val:ℝ)^2+60*l/N.val^2)^2 := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  have r : Regular U := fun x i j hij => (p x i j hij).trans (b.trans (by norm_num))
  obtain ⟨ρ,h,k,v,a⟩ := lattice_remainder cut U (fun i j hij x => p x i j hij.ne) t
  have y := isHermitian_conjTranspose_mul_self (overlap cut U)
  have z := lattice_count cut U r ρ h (fun x => by linarith only [b,k x]) a
    y.eigenvectorUnitary y.eigenvalues y.spectral_theorem s
  refine z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by norm_num))
  · have := ell_nonneg ρ
    positivity
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [v]) (by positivity)) _

/-- Curvature averaged over the volume. No parameter from an interacting
flow is needed. This form also applies on the boundary of the smooth support. -/
theorem curvature_count (cut : Lattice N) (U : GaugeField (N*2)) (s : ℝ)
    (p : ∀ x i j, i ≠ j → ‖adjoint (plaquette (fermionLinks U) x i j)-1‖ ≤ 1/125) :
    fraction (overlap cut (fermionLinks U)) s ≤
      72*(15*s^2+1/(N.val:ℝ)^2+240*Real.sqrt (Readings.curvatureSum U/N.val^4))^2 := by
  have t := from_squares cut (fermionLinks U) s le_rfl p (fun _ _ hij => tile_total U hij)
  have a : 0 ≤ Readings.curvatureSum U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_div a,show (N.val:ℝ)^4=((N.val:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  convert t using 1
  ring

theorem smooth_count (cut : Lattice N) (U : GaugeField (N*2)) (s : ℝ)
    {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c) (p : U ∈ tsupport (wilsonWeight β c)) :
    fraction (overlap cut (fermionLinks U)) s ≤
      72*(15*s^2+1/(N.val:ℝ)^2+240*Real.sqrt (Readings.curvatureSum U/N.val^4))^2 :=
  curvature_count cut U s (Wilson.support_plaquettes hc p)

theorem sharp_count (cut : Lattice N) (U : GaugeField (N*2)) (s : ℝ)
    {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/1000) (p : U ∈ Occupied.hardSet _ t) :
    fraction (overlap cut (fermionLinks U)) s ≤
      72*(15*s^2+1/(N.val:ℝ)^2+480*t)^2 := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  have j (x i j) (h : i ≠ j) : ‖adjoint (plaquette (fermionLinks U) x i j)-1‖ ≤ 8*t := by
    have q := adjoint_near (plaquette (fermionLinks U) x i j)
    change _ ≤ 2*size _ at q
    linarith only [q,loop_size U ((Occupied.hard_condition U t).mp p) x h]
  have e := from_squares cut (fermionLinks U) s (by linarith only [b] : 8*t ≤ 1/125) j
    (fun i j' h => (ell_mono (fun _ => norm_nonneg _) (fun x => j x i j' h.ne)).trans_eq
      (ell_const (by positivity) _))
  convert e using 1
  field_simp
  ring

end
end Paper.LowModes
