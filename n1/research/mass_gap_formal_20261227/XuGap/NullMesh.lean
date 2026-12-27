import XuGap.CapTurn

/-!
# A cubic mesh for null momenta

At resolution 1/n use at most (2n+1)^3 bins. A representative on the
unit sphere is needed only for an occupied bin. Boosting down along
that representative sends the whole bin below 2E/n.
-/
noncomputable section
open Real Set Filter Topology
open scoped InnerProductSpace
namespace XuGap

abbrev SkyBin (n : ℕ) := Fin 3 → Fin (2*n+1)

theorem sky_count (n : ℕ) : Fintype.card (SkyBin n) = (2*n+1)^3 := by
  simp [SkyBin,Fintype.card_fun]

def skyCode (n : ℕ) (x : Spatial) (hx : ‖x‖ = 1) : SkyBin n := fun i =>
  ⟨⌊(x i+1)*n⌋₊,by
    have h := (abs_le.mp ((spatial_abs x i).trans_eq hx)).2
    have h' : (x i+1)*(n:ℝ) ≤ ↑(2*n:ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h')⟩

theorem sky_coordinate {x y : Spatial} {n : ℕ} (hn : 0 < n) {hx : ‖x‖ = 1} {hy : ‖y‖ = 1}
    (h : skyCode n x hx = skyCode n y hy) (i : Fin 3) :
    |(x-y) i| ≤ 1 / (n:ℝ) := by
  have a := (abs_le.mp ((spatial_abs x i).trans_eq hx)).1
  have b := (abs_le.mp ((spatial_abs y i).trans_eq hy)).1
  have h₁ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ x i+1) (Nat.cast_nonneg (α := ℝ) n))
  have h₂ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ y i+1) (Nat.cast_nonneg (α := ℝ) n))
  have h₃ := Nat.lt_floor_add_one ((x i+1)*n)
  have h₄ := Nat.lt_floor_add_one ((y i+1)*n)
  have eq : ⌊(x i+1)*n⌋₊ = ⌊(y i+1)*n⌋₊ := congrArg Fin.val (congrFun h i)
  rw [eq] at h₁ h₃
  have hp : 0 < (n:ℝ) := by positivity
  change |x i - y i| ≤ _
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> linarith

theorem sky_distance {x y : Spatial} {n : ℕ} (hn : 0 < n) {hx : ‖x‖ = 1} {hy : ‖y‖ = 1}
    (h : skyCode n x hx = skyCode n y hy) :
    ‖x-y‖^2 ≤ 3 / (n:ℝ)^2 := by
  have b (i : Fin 3) : ((x-y) i)^2 ≤ (1/(n:ℝ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (sky_coordinate hn h i) _
  rw [spatial_sq,show 3/(n:ℝ)^2 = 3*(1/(n:ℝ))^2 by ring]
  linarith [b 0,b 1,b 2]

def skyAxis (n : ℕ) (i : SkyBin n) : Spatial := by
  classical
  exact if h : ∃ x : Spatial, ∃ hx : ‖x‖ = 1, skyCode n x hx = i then h.choose else pole

theorem skyAxis_spec (n : ℕ) (x : Spatial) (hx : ‖x‖ = 1) :
    ∃ ha : ‖skyAxis n (skyCode n x hx)‖ = 1,
      skyCode n (skyAxis n (skyCode n x hx)) ha = skyCode n x hx := by
  have h : ∃ y : Spatial, ∃ hy : ‖y‖ = 1, skyCode n y hy = skyCode n x hx := ⟨x,hx,rfl⟩
  rw [show skyAxis n (skyCode n x hx) = h.choose by rw [skyAxis,dif_pos h]]
  exact h.choose_spec

theorem skyAxis_unit (n : ℕ) (i : SkyBin n) : ‖skyAxis n i‖ = 1 := by
  unfold skyAxis
  split
  · rename_i h
    exact h.choose_spec.choose
  exact pole_norm

def downEnergy (n : ℕ) (u : Spatial) (p : ℝ × Spatial) : ℝ :=
  ((n:ℝ)*(p.1-⟪p.2,u⟫_ℝ) + (p.1+⟪p.2,u⟫_ℝ)/n)/2

theorem down_factor {n : ℕ} (hn : 0 < n) {x u : Spatial}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hd : ‖x-u‖^2 ≤ 3/(n:ℝ)^2) :
    ((n:ℝ)*(1-⟪x,u⟫_ℝ) + (1+⟪x,u⟫_ℝ)/n)/2 ≤ 2/n := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [norm_sub_sq_real,hx,hu,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)] at hd
  have h := (abs_le.mp (abs_real_inner_le_norm x u)).2
  rw [hx,hu] at h
  rw [le_div_iff₀ hp]
  have e : (((n:ℝ)*(1-⟪x,u⟫_ℝ) + (1+⟪x,u⟫_ℝ)/n)/2)*n =
      ((n:ℝ)^2*(1-⟪x,u⟫_ℝ) + (1+⟪x,u⟫_ℝ))/2 := by
    field_simp
    ring
  rw [e]
  linarith

def puncturedBand (E : ℝ) : Set (ℝ × Spatial) :=
  {p | 0 < p.1 ∧ p.1 ≤ E ∧ ‖p.2‖ = p.1}

theorem sky_cover {n : ℕ} (hn : 0 < n) (E : ℝ) :
    puncturedBand E ⊆ ⋃ i : SkyBin n, {p | downEnergy n (skyAxis n i) p ≤ 2*E/n} := by
  rintro ⟨t,y⟩ ⟨ht,hE,hy⟩
  change 0 < t at ht
  change t ≤ E at hE
  change ‖y‖ = t at hy
  let x := t⁻¹ • y
  have hx : ‖x‖ = 1 := by
    rw [show x = t⁻¹ • y from rfl,norm_smul,norm_inv,Real.norm_of_nonneg ht.le,hy,
      inv_mul_cancel₀ ht.ne']
  let i := skyCode n x hx
  obtain ⟨hu,h⟩ := skyAxis_spec n x hx
  refine mem_iUnion.mpr ⟨i,?_⟩
  have b := down_factor hn hx hu (sky_distance hn h.symm)
  have hm := mul_le_mul_of_nonneg_left b ht.le
  change ((n:ℝ)*(t-⟪y,skyAxis n i⟫_ℝ) + (t+⟪y,skyAxis n i⟫_ℝ)/n)/2 ≤ _
  have e : ⟪y,skyAxis n i⟫_ℝ = t*⟪x,skyAxis n i⟫_ℝ := by
    rw [← real_inner_smul_left,show x = t⁻¹ • y from rfl,smul_inv_smul₀ ht.ne']
  rw [e]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg n))
  rw [mul_comm 2,mul_div_assoc]
  refine le_trans (le_of_eq ?_) hm
  dsimp [i]
  ring

#print axioms XuGap.sky_count
#print axioms XuGap.sky_coordinate
#print axioms XuGap.sky_distance
#print axioms XuGap.skyAxis_spec
#print axioms XuGap.skyAxis_unit
#print axioms XuGap.down_factor
#print axioms XuGap.sky_cover
end XuGap
