import FermionRecovery

/-!
# Positive polarized measurements for arbitrary paired spin and color columns
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

theorem partner_add (x y : Fields n) :
    gridJ physicalJ (x+y) = gridJ physicalJ x + gridJ physicalJ y := by
  apply ext_inner_left ℂ
  intro z
  have e := field_anti (gridJ physicalJ z) (x+y)
  rw [field_square,inner_neg_left,inner_add_right,map_add,←field_anti,←field_anti,
    field_square,inner_neg_left,inner_neg_left,←neg_add,neg_inj] at e
  rw [inner_add_right,e]

theorem partner_smul (c : ℂ) (x : Fields n) :
    gridJ physicalJ (c • x) = conj c • gridJ physicalJ x := by
  apply ext_inner_left ℂ
  intro z
  have e := field_anti (gridJ physicalJ z) (c • x)
  rw [field_square,inner_neg_left,inner_smul_right,map_mul,←field_anti,field_square,
    inner_neg_left,mul_neg,neg_inj] at e
  rw [inner_smul_right,e]

def createPair (x : Fields n) (b : State n) :=
  insertField x (insertField (gridJ physicalJ x) b)

theorem pair_insert (x y : Fields n) (b : State n) :
    createPair x (insertField y b) = insertField y (createPair x b) := by
  unfold createPair
  rw [eq_neg_of_add_eq_zero_left (insert_car _ y b),map_neg,
    eq_neg_of_add_eq_zero_left (insert_car _ y _),neg_neg]

theorem pair_swap (x y : Fields n) (b : State n) :
    createPair x (createPair y b) = createPair y (createPair x b) := by
  change createPair x (insertField y (insertField (gridJ physicalJ y) b)) = _
  rw [pair_insert,pair_insert]
  rfl

theorem pair_kill (x : Fields n) (b : State n) :
    insertField x (createPair x b) = 0 ∧ insertField (gridJ physicalJ x) (createPair x b) = 0 := by
  unfold createPair
  rw [insert_square,eq_neg_of_add_eq_zero_left (insert_car _ x _),insert_square,map_zero,neg_zero]
  trivial

def response (l r : State n) (x y : Fields n) : ℝ :=
  (⟪l,createPair x (createPair y r)⟫_ℂ).re

theorem response_swap (l r : State n) (x y : Fields n) :
    response l r x y = response l r y x := by rw [response,pair_swap]; rfl

theorem response_zero (l r : State n) (x : Fields n) :
    response l r x x = 0 := by
  unfold response
  change (⟪l,insertField x (insertField (gridJ physicalJ x) (createPair x r))⟫_ℂ).re = 0
  rw [(pair_kill x _).2,map_zero,inner_zero_right,Complex.zero_re]

theorem response_nn (a : Roster (physicalPlus n) m) (b : Roster P k) (x y : Fields n) :
    0 ≤ response a.ket b.ket x y := by
  have h := bare_sign a.toBare ((b.add y).add x) a.orth
  rw [bare_front,bare_front] at h
  rw [response,createPair,createPair,h,Complex.ofReal_re]
  exact norm_nonneg _

theorem pair_line (x : Fields n) (c d : ℂ) (r : State n) :
    createPair (c • x + d • gridJ physicalJ x) r =
    ((‖c‖^2+‖d‖^2:ℝ):ℂ) • createPair x r := by
  have t (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have neg : insertField (-x) r = -insertField x r := by simpa using insert_scale (-1) x r
  simp only [createPair,partner_add,partner_smul,field_square,insert_add,insert_scale,neg,
    map_add,map_smul,map_neg,insert_square,Complex.ofReal_add,t]
  rw [eq_neg_of_add_eq_zero_left (insert_car (gridJ physicalJ x) x r)]
  module

theorem response_line (l r : State n) (x y : Fields n) (c d : ℂ) :
    response l r (c • x + d • gridJ physicalJ x) y =
      (‖c‖^2+‖d‖^2) * response l r x y := by
  rw [response,pair_line,inner_smul_right,Complex.re_ofReal_mul]; rfl

theorem pair_parallelogram (x y : Fields n) (b : State n) :
    createPair (x+y) b + createPair (x-y) b = 2 • createPair x b + 2 • createPair y b := by
  have t (v : Fields n) (z : State n) :
      insertField (-v) z = -insertField v z := by simpa using insert_scale (-1) v z
  unfold createPair
  rw [field_sub]
  simp only [partner_add,sub_eq_add_neg,insert_add,t,map_add,map_neg,two_smul]
  abel

theorem response_add_le (a : Roster (physicalPlus n) m) (b : Roster P k) (x y z : Fields n) :
    response a.ket b.ket (x+y) z ≤ 2*response a.ket b.ket x z + 2*response a.ket b.ket y z := by
  refine (le_add_of_nonneg_right (response_nn a b (x-y) z)).trans_eq ?_
  unfold response
  rw [←Complex.add_re,←inner_add_right,pair_parallelogram]
  simp only [two_smul,inner_add_right,Complex.add_re,two_mul]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.partner_add
#print axioms XuGap.MagneticGrid.Centered.partner_smul
#print axioms XuGap.MagneticGrid.Centered.pair_insert
#print axioms XuGap.MagneticGrid.Centered.pair_swap
#print axioms XuGap.MagneticGrid.Centered.pair_kill
#print axioms XuGap.MagneticGrid.Centered.response_swap
#print axioms XuGap.MagneticGrid.Centered.response_zero
#print axioms XuGap.MagneticGrid.Centered.response_nn
#print axioms XuGap.MagneticGrid.Centered.pair_line
#print axioms XuGap.MagneticGrid.Centered.response_line
#print axioms XuGap.MagneticGrid.Centered.pair_parallelogram
#print axioms XuGap.MagneticGrid.Centered.response_add_le

/-!
# Real quadratic costs on the full microscopic occupation sector
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

theorem response_quadratic (l r : State n) (x y z : Fields n) (t : ℝ) :
    response l r ((t:ℂ) • x + y) z =
    response l r x z * t^2 +
      (response l r (x+y) z - response l r x z - response l r y z)*t +
      response l r y z := by
  simp only [response,createPair,partner_add,partner_smul,Complex.conj_ofReal,insert_add,
    insert_scale,map_add,map_smul,inner_add_right,inner_smul_right,Complex.add_re,
    Complex.re_ofReal_mul]
  ring

theorem response_discriminant (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y z : Fields n) :
    (response a.ket b.ket (x+y) z - response a.ket b.ket x z - response a.ket b.ket y z)^2 ≤
      4 * response a.ket b.ket x z * response a.ket b.ket y z := by
  let q := response a.ket b.ket
  let r := q (x+y) z - q x z - q y z
  have h (t : ℝ) : 0 ≤ q x z * t^2 + r*t + q y z := by
    rw [←response_quadratic a.ket b.ket x y z t]
    exact response_nn a b _ _
  change r^2 ≤ 4 * q x z * q y z
  rcases (response_nn a b x z).eq_or_lt with e|p
  · change 0 = q x z at e
    have hr : r = 0 := by
      by_contra c
      have w := h (-(q y z+1)/r)
      rw [←e,zero_mul,zero_add,mul_div_cancel₀ _ c] at w
      linarith
    rw [←e,hr]
    simp
  have hp : 0 < q x z := p
  have w := h (-r/(2*q x z))
  have eq : 4 * q x z * (q x z * (-r/(2*q x z))^2 + r*(-r/(2*q x z)) + q y z) =
      4 * q x z * q y z - r^2 := by field_simp; ring
  have result := mul_nonneg (show 0 ≤ 4 * q x z by positivity) w
  rw [eq] at result
  exact sub_nonneg.mp result

theorem response_null (a : Roster (physicalPlus n) m) (b : Roster P k)
    {x : Fields n} (y z : Fields n) (h : response a.ket b.ket x z = 0) :
    response a.ket b.ket (x+y) z = response a.ket b.ket y z := by
  have e := response_discriminant a b x y z
  rw [h,sub_zero,mul_zero,zero_mul] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))

theorem response_triangle (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y z : Fields n) :
    √(response a.ket b.ket (x+y) z) ≤
      √(response a.ket b.ket x z) + √(response a.ket b.ket y z) := by
  have e := response_discriminant a b x y z
  have px := response_nn a b x z
  have py := response_nn a b y z
  have h : response a.ket b.ket (x+y) z - response a.ket b.ket x z - response a.ket b.ket y z ≤
      2*√(response a.ket b.ket x z)*√(response a.ket b.ket y z) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt px,Real.sq_sqrt py]
    norm_num
    exact e
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt px,Real.sq_sqrt py]
  linarith only [h]

theorem response_change (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y z : Fields n) :
    response a.ket b.ket x z ≤
      2 * response a.ket b.ket (x-y) z + 2 * response a.ket b.ket y z := by
  simpa only [sub_add_cancel] using response_add_le a b (x-y) y z

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.response_quadratic
#print axioms XuGap.MagneticGrid.Centered.response_discriminant
#print axioms XuGap.MagneticGrid.Centered.response_null
#print axioms XuGap.MagneticGrid.Centered.response_triangle
#print axioms XuGap.MagneticGrid.Centered.response_change

/-!
# The two detected quaternionic lines span all fields modulo null columns
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

theorem pair_annihilation (x z : Fields n) (r : State n)
    (h : eraseField z r = 0) (e : ⟪z,x⟫_ℂ = 0) (g : ⟪z,gridJ physicalJ x⟫_ℂ = 0) :
    eraseField z (createPair x r) = 0 := by
  have t := field_car z (gridJ physicalJ x) r
  rw [h,map_zero,add_zero,g,zero_smul] at t
  have s := field_car z x (insertField (gridJ physicalJ x) r)
  rw [t,map_zero,add_zero,e,zero_smul] at s
  exact s

theorem paired_cross_span (a : Roster (physicalPlus n) m) (b : Roster P k)
    (h : 0 < response a.ket b.ket x y) :
    span ℂ (Set.range ![x, gridJ physicalJ x, y, gridJ physicalJ y]) ⊔
      (P ⊔ (physicalPlus n)ᗮ) = ⊤ := by
  let s := span ℂ (Set.range ![x, gridJ physicalJ x, y, gridJ physicalJ y])
  let T := s ⊔ (P ⊔ (physicalPlus n)ᗮ)
  change T = ⊤
  rw [← orthogonal_eq_bot_iff]
  by_contra ne
  obtain ⟨z,hz,nz⟩ := exists_mem_ne_zero_of_ne_bot ne
  have via (A : Submodule ℂ (Fields n)) (e : A ≤ T) : z ∈ Aᗮ :=
    (mem_orthogonal' _ _).mpr fun t ht => (mem_orthogonal' T z).mp hz _ (e ht)
  have hp : z ∈ physicalPlus n := by
    rw [←orthogonal_orthogonal (physicalPlus n)]
    exact via _ (le_sup_of_le_right le_sup_right)
  have hq : z ∈ Pᗮ := via _ (le_sup_of_le_right le_sup_left)
  have col (i : Fin 4) : ⟪z,(![x, gridJ physicalJ x, y, gridJ physicalJ y] i)⟫_ℂ = 0 :=
    (mem_orthogonal' s z).mp (via _ le_sup_left) _ (subset_span (Set.mem_range_self i))
  have e := pair_annihilation y z b.ket (roster_empty b hq) (col 2) (col 3)
  have d := pair_annihilation x z _ e (col 0) (col 1)
  have w := filled_both nz d (roster_full a hp)
  rw [response,inner_eq_zero_symm.mp w,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem paired_resolve (a : Roster (physicalPlus n) m) (b : Roster P k)
    (h : 0 < response a.ket b.ket x y) (f : Fields n) :
    ∃ c d r s : ℂ, ∃ u ∈ P, ∃ v ∈ (physicalPlus n)ᗮ,
      f = (u+v) + ((c • x + d • gridJ physicalJ x) + (r • y + s • gridJ physicalJ y)) := by
  have p : f ∈ span ℂ (Set.range ![x,gridJ physicalJ x,y,gridJ physicalJ y]) ⊔
      (P ⊔ (physicalPlus n)ᗮ) := by rw [paired_cross_span a b h]; exact mem_top
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_sup.mp p
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hw
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hz
  refine ⟨c 0,c 1,c 2,c 3,u,hu,v,hv,?_⟩
  rw [Fin.sum_univ_four]
  change (c 0 • x+c 1 • gridJ physicalJ x+c 2 • y+c 3 • gridJ physicalJ y)+(u+v) = _
  abel

theorem paired_null (a : Roster (physicalPlus n) m) (b : Roster P k)
    (hu : u ∈ P) (hv : v ∈ (physicalPlus n)ᗮ) (y z : Fields n) :
    response a.ket b.ket ((u+v)+y) z = response a.ket b.ket y z := by
  have t : response a.ket b.ket u z = 0 := by
    change (⟪a.ket,insertField u (insertField (gridJ physicalJ u) (createPair z b.ket))⟫_ℂ).re = 0
    rw [eq_neg_of_add_eq_zero_left (insert_car u _ _),←pair_insert,roster_full b hu]
    simp [createPair]
  have e : response a.ket b.ket v z = 0 := by
    change (⟪a.ket,insertField v (insertField (gridJ physicalJ v) (createPair z b.ket))⟫_ℂ).re = 0
    rw [←erase_adjoint,roster_empty a hv,inner_zero_left,Complex.zero_re]
  rw [add_assoc,response_null a b _ z t,response_null a b _ z e]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.pair_annihilation
#print axioms XuGap.MagneticGrid.Centered.paired_cross_span
#print axioms XuGap.MagneticGrid.Centered.paired_resolve
#print axioms XuGap.MagneticGrid.Centered.paired_null
