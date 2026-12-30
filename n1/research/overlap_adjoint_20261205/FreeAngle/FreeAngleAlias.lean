import SignedCellColumn

/-!
# Centered representatives and multiplication of the two odd widths
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

abbrev oddSide (k : ℕ) := 2*k+1

def joinHalf (l k : ℕ) := l + oddSide l * k

theorem side_mul (l k : ℕ) : oddSide (joinHalf l k) = oddSide l * oddSide k := by
  unfold joinHalf oddSide
  ring

def label (l : ℕ) (j : Digit (oddSide l)) : Alias :=
  fun μ => ((j μ).val:ℤ) - l

theorem label_mem (l : ℕ) (j : Digit (oddSide l)) : label l j ∈ centeredAliases l := by
  rw [centeredAliases,Fintype.mem_piFinset]
  intro μ
  rw [Finset.mem_Icc]
  have h : (j μ).val < 2*l+1 := (j μ).isLt
  unfold label
  omega

theorem label_inj (l : ℕ) : Function.Injective (label l) := by
  intro j r h
  funext μ
  apply Fin.ext
  have he := congrFun h μ
  unfold label at he
  omega

theorem label_onto (l : ℕ) {r : Alias} (hr : r ∈ centeredAliases l) :
    ∃ j, label l j = r := by
  have hh (μ : Fin 4) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr μ)
  refine ⟨fun μ => ⟨(r μ + l).toNat,?_⟩,?_⟩
  · unfold oddSide
    have := hh μ
    omega
  · funext μ
    have := hh μ
    simp only [label]
    omega

def central (l : ℕ) : Digit (oddSide l) := fun _ => ⟨l,by unfold oddSide; omega⟩

theorem label_central (l : ℕ) : label l (central l) = 0 := by funext μ; simp [label,central]

theorem label_sum {R : Type} [AddCommMonoid R] (l : ℕ) (f : Alias → R) :
    ∑ j : Digit (oddSide l), f (label l j) = ∑ r ∈ centeredAliases l, f r := by
  refine Finset.sum_bij (fun j _ => label l j) (fun j _ => label_mem l j)
    (fun _ _ _ _ e => label_inj l e) ?_ (fun _ _ => rfl)
  intro r hr
  obtain ⟨j,hj⟩ := label_onto l hr
  exact ⟨j,Finset.mem_univ _,hj⟩

def fused (l k : ℕ) (z : Digit (oddSide l) × Digit (oddSide k)) : Digit (oddSide (joinHalf l k)) :=
  fun μ => ⟨(z.2 μ).val * oddSide l + (z.1 μ).val,by
    rw [side_mul, Nat.mul_comm (oddSide l)]
    have hh := Nat.mul_le_mul_right (oddSide l) (z.2 μ).isLt
    rw [Nat.succ_mul] at hh
    have := (z.1 μ).isLt
    omega⟩

theorem fused_inj (l k : ℕ) : Function.Injective (fused l k) := by
  rintro ⟨j,r⟩ ⟨i,s⟩ e
  have h (μ : Fin 4) : j μ=i μ ∧ ((r μ).val:ℤ)=(s μ).val := by
    apply digit_unique
    have he := congrArg Fin.val (congrFun e μ)
    simp only [fused] at he
    exact_mod_cast he
  exact Prod.ext (funext fun μ => (h μ).1)
    (funext fun μ => Fin.ext (by exact_mod_cast (h μ).2))

def fusion (l k : ℕ) : Digit (oddSide l) × Digit (oddSide k) ≃ Digit (oddSide (joinHalf l k)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fused_inj l k,by
    simp only [Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,side_mul,mul_pow]⟩)

theorem label_fusion (l k : ℕ) (j : Digit (oddSide l)) (r : Digit (oddSide k)) (μ : Fin 4) :
    label (joinHalf l k) (fusion l k (j,r)) μ =
      label l j μ + (oddSide l:ℤ)*label k r μ := by
  change (((r μ).val*oddSide l+(j μ).val:ℕ):ℤ)-(joinHalf l k:ℤ) = _
  unfold label joinHalf
  push_cast
  ring

theorem momenta_fusion (l k : ℕ) (p : Momentum) (j : Digit (oddSide l)) (r : Digit (oddSide k)) :
    aliasArg (oddSide (joinHalf l k)) p (label (joinHalf l k) (fusion l k (j,r))) =
    aliasArg (oddSide k) (aliasArg (oddSide l) p (label l j)) (label k r) := by
  funext μ
  have h : (0:ℝ) < oddSide l := by unfold oddSide; positivity
  have h' : (0:ℝ) < oddSide k := by unfold oddSide; positivity
  unfold aliasArg
  rw [label_fusion,side_mul]
  push_cast
  field_simp
  ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.oddSide
#print axioms XuGap.MagneticGrid.SignedCell.joinHalf
#print axioms XuGap.MagneticGrid.SignedCell.side_mul
#print axioms XuGap.MagneticGrid.SignedCell.label
#print axioms XuGap.MagneticGrid.SignedCell.label_mem
#print axioms XuGap.MagneticGrid.SignedCell.label_inj
#print axioms XuGap.MagneticGrid.SignedCell.label_onto
#print axioms XuGap.MagneticGrid.SignedCell.central
#print axioms XuGap.MagneticGrid.SignedCell.label_central
#print axioms XuGap.MagneticGrid.SignedCell.label_sum
#print axioms XuGap.MagneticGrid.SignedCell.fused
#print axioms XuGap.MagneticGrid.SignedCell.fused_inj
#print axioms XuGap.MagneticGrid.SignedCell.fusion
#print axioms XuGap.MagneticGrid.SignedCell.label_fusion
#print axioms XuGap.MagneticGrid.SignedCell.momenta_fusion

/-!
# The full centered Dirichlet product, with all removable values
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open XuGap.NativeSmoothBandDirichlet947
open XuGap.ActualNativeComplexFilled XuGap.ActualNativeComplexPeriod

theorem dirichlet_shift (l : ℕ) (x : ℝ) (z : ℤ) :
    dirichletBox l (x+z*(2*Real.pi)) = dirichletBox l x := by
  apply Complex.ofReal_injective
  rw [←dirichlet_real,←dirichlet_real]
  push_cast
  exact dirichlet_periodic _ _ _

theorem dirichlet_sin (l : ℕ) (x : ℝ) :
    Real.sin (x/2) * dirichletBox l x =
      Real.sin ((oddSide l:ℝ)*x/2) / oddSide l := by
  rw [dirichletBox,←mul_div_assoc,dirichlet_telescoping]

theorem dirichlet_compose (l k : ℕ) (x : ℝ) (hx : |x| ≤ Real.pi) :
    dirichletBox (joinHalf l k) x = dirichletBox l ((oddSide k:ℝ)*x) * dirichletBox k x := by
  by_cases hz : x = 0
  · subst x
    rw [mul_zero,dirichletBox_zero,dirichletBox_zero,dirichletBox_zero,mul_one]
  have hs : Real.sin (x/2) ≠ 0 := by
    intro he
    have h := half_sin_lower x hx
    rw [he,abs_zero] at h
    exact (not_lt.mpr h) (div_pos (abs_pos.mpr hz) Real.pi_pos)
  apply mul_left_cancel₀ hs
  rw [dirichlet_sin,mul_comm (dirichletBox l _),←mul_assoc,dirichlet_sin,
    div_mul_eq_mul_div,dirichlet_sin,side_mul,Nat.cast_mul,div_div,←mul_assoc]

theorem box_compose (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    (r : Alias) (hr : r ∈ centeredAliases k) :
    boxProduct (oddSide (joinHalf l k)) (aliasArg (oddSide k) p r) =
    boxProduct (oddSide l) p * boxProduct (oddSide k) (aliasArg (oddSide k) p r) := by
  let q := aliasArg (oddSide k) p r
  have hq : ∀ i, |q i| ≤ Real.pi := centeredAliases_arg k p hp r hr
  have hN : (oddSide k:ℝ) ≠ 0 := by unfold oddSide; positivity
  unfold boxProduct
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro μ _
  change boxFactor (oddSide (joinHalf l k)) (q μ) =
    boxFactor (oddSide l) (p μ) * boxFactor (oddSide k) (q μ)
  have he : (oddSide k:ℝ) * q μ = p μ + (r μ:ℝ) * (2*Real.pi) := by
    dsimp [q,aliasArg]
    rw [mul_div_cancel₀ _ hN,mul_comm (r μ:ℝ)]
  rw [←dirichletBox_eq _ _ (hq μ),←dirichletBox_eq _ _ (hp μ),←dirichletBox_eq _ _ (hq μ),
    dirichlet_compose l k _ (hq μ),he,dirichlet_shift]

def aliasPoint (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) :=
  aliasArg (oddSide l) p (label l j)

theorem alias_cube (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    (j : Digit (oddSide l)) : ∀ i, |aliasPoint l p j i| ≤ Real.pi :=
  centeredAliases_arg l p hp _ (label_mem l j)

def amplitude (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) : ℝ :=
  (Real.sqrt (oddSide l))⁻¹ * boxProduct (oddSide l) (aliasPoint l p j)^4

theorem amplitude_sq (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) :
    amplitude l p j ^ 2 =
      (oddSide l:ℝ)⁻¹ * boxProduct (oddSide l) (aliasPoint l p j)^8 := by
  rw [amplitude,mul_pow,inv_pow,Real.sq_sqrt (by positivity),←pow_mul]

theorem graph_coefficient (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    (j : Digit (oddSide l)) (r : Digit (oddSide k)) (μ : Fin 4) :
    graphTerm (oddSide (joinHalf l k)) p (label (joinHalf l k) (fusion l k (j,r))) μ =
      amplitude l p j ^ 2 * graphTerm (oddSide k) (aliasPoint l p j) (label k r) μ := by
  have he := box_compose l k _ (alias_cube l p hp j) _ (label_mem k r)
  rw [amplitude_sq]
  unfold graphTerm
  rw [momenta_fusion]
  unfold aliasPoint at *
  rw [he,side_mul,Nat.cast_mul,mul_inv,mul_pow]
  ring

theorem graph_grouping (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) (μ : Fin 4) :
    smoothBandWidth (joinHalf l k) p μ =
      ∑ j : Digit (oddSide l), amplitude l p j ^ 2 * smoothBandWidth k (aliasPoint l p j) μ := by
  unfold smoothBandWidth smoothGraphVector
  rw [←label_sum,←Equiv.sum_comp (fusion l k),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←label_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => graph_coefficient l k p hp j r μ

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.dirichlet_shift
#print axioms XuGap.MagneticGrid.SignedCell.dirichlet_sin
#print axioms XuGap.MagneticGrid.SignedCell.dirichlet_compose
#print axioms XuGap.MagneticGrid.SignedCell.box_compose
#print axioms XuGap.MagneticGrid.SignedCell.aliasPoint
#print axioms XuGap.MagneticGrid.SignedCell.alias_cube
#print axioms XuGap.MagneticGrid.SignedCell.amplitude
#print axioms XuGap.MagneticGrid.SignedCell.amplitude_sq
#print axioms XuGap.MagneticGrid.SignedCell.graph_coefficient
#print axioms XuGap.MagneticGrid.SignedCell.graph_grouping

/-!
# An inverse bound on the principal amplitude and the total squared weights
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

theorem elementary_center (L : ℕ) (hL : 0 < L) (x : ℝ) (hx : |x| ≤ Real.pi) :
    (1/2:ℝ) ≤ |boxFactor L (x/L)| := by
  have hn : (0:ℝ) < L := by exact_mod_cast hL
  by_cases h0 : x/L=0
  · simp only [h0,boxFactor,if_true,abs_one]
    norm_num
  have h1 : |x/L| ≤ Real.pi := by
    rw [abs_div,abs_of_pos hn]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hL : (1:ℝ)≤L)).trans hx
  have hs : 0 < |Real.sin (x/L/2)| := (div_pos (abs_pos.mpr h0) Real.pi_pos).trans_le
    (half_sin_lower _ h1)
  rw [boxFactor,if_neg h0,mul_div_cancel₀ _ hn.ne',abs_div,abs_mul,abs_of_pos hn]
  apply (le_div_iff₀ (mul_pos hn hs)).mpr
  have hb : |Real.sin (x/L/2)| ≤ |x/L/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_div,abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  calc
    _ ≤ 1/2*((L:ℝ)*(|x|/L/2)) := by gcongr
    _ = |x|/4 := by field_simp; ring
    _ ≤ |x|/Real.pi := div_le_div_of_nonneg_left (abs_nonneg _) Real.pi_pos Real.pi_lt_four.le
    _ ≤ _ := half_sin_lower x hx

theorem box_center (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    (1/2:ℝ)^4 ≤ |boxProduct (oddSide l) (aliasPoint l p (central l))| := by
  rw [aliasPoint,label_central,boxProduct,Finset.abs_prod]
  have he : (1/2:ℝ)^4 = ∏ _μ : Fin 4, (1/2:ℝ) := by simp
  rw [he]
  apply Finset.prod_le_prod (by intros; norm_num)
  intro i _
  simpa [aliasArg] using elementary_center (oddSide l) (by unfold oddSide; omega) (p i) (hp i)

theorem amplitude_lower (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    (1/2:ℝ)^16 / Real.sqrt (oddSide l) ≤ amplitude l p (central l) := by
  rw [amplitude,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := pow_le_pow_left₀ (by positivity) (box_center l p hp) 4
  rwa [←pow_mul,←abs_pow,abs_of_nonneg (by positivity)] at h

theorem amplitude_pos (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    0 < amplitude l p (central l) := by
  refine lt_of_lt_of_le ?_ (amplitude_lower l p hp)
  unfold oddSide
  positivity

theorem amplitude_inverse (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    ‖((amplitude l p (central l):ℂ))⁻¹‖ ≤ (2:ℝ)^16 * Real.sqrt (oddSide l) := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amplitude_pos l p hp)]
  refine (inv_anti₀ (by unfold oddSide; positivity) (amplitude_lower l p hp)).trans_eq ?_
  rw [inv_div,div_eq_mul_inv,←inv_pow,one_div,inv_inv,mul_comm]

theorem amplitude_sum (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    ∑ j : Digit (oddSide l), ‖(amplitude l p j:ℂ)‖^2 ≤
      (16*axisSum^2 / Real.sqrt (oddSide l))^2 := by
  have hL : 0 < oddSide l := by unfold oddSide; omega
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,amplitude_sq]
  rw [←Finset.mul_sum,div_pow,Real.sq_sqrt (by positivity),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j : Digit (oddSide l), 256*aliasWeight (label l j) :=
      Finset.sum_le_sum (fun j _ => boxProduct_alias_bound _ hL p hp _ (alias_cube l p hp j))
    _ = 256 * ∑ r ∈ centeredAliases l, aliasWeight r := by rw [←Finset.mul_sum,label_sum]
    _ ≤ 256 * axisSum^4 := mul_le_mul_of_nonneg_left (aliasWeight_sum_bound _) (by norm_num)
    _ = _ := by ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.elementary_center
#print axioms XuGap.MagneticGrid.SignedCell.box_center
#print axioms XuGap.MagneticGrid.SignedCell.amplitude_lower
#print axioms XuGap.MagneticGrid.SignedCell.amplitude_pos
#print axioms XuGap.MagneticGrid.SignedCell.amplitude_inverse
#print axioms XuGap.MagneticGrid.SignedCell.amplitude_sum
