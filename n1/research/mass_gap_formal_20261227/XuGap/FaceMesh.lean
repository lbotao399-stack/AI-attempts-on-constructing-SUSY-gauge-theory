import XuGap.FaceAxis

/-!
# A quadratic cover of the spatial unit sphere

Select one representative per occupied face bin. In particular the
choice of the axis is made independently of any spectral measure.
This alternative to cap packing has a larger absolute constant.
-/
noncomputable section
open Real
namespace XuGap

abbrev FaceBin (n : ℕ) :=
  Fin 3 × Bool × Fin (2*(5*n)+1) × Fin (2*(5*n)+1)

def faceIndex (x : Spatial) (hx : ‖x‖ = 1) : Fin 3 := (axis_large x hx).choose

def faceCode (n : ℕ) (x : Spatial) (hx : ‖x‖ = 1) : FaceBin n :=
  let i := faceIndex x hx
  (i, decide (0 ≤ x i), skyCode (5*n) x hx (i+1), skyCode (5*n) x hx (i+2))

theorem face_count {n : ℕ} (hn : 0 < n) :
    (Fintype.card (FaceBin n) : ℝ) ≤ 726*(n:ℝ)^2 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [FaceBin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  have he : 2*(5*(n:ℝ))+1 ≤ 11*n := by linarith
  have hs := pow_le_pow_left₀ (by positivity) he 2
  linarith

theorem face_coordinate {x y : Spatial} {n : ℕ} (hn : 0 < n)
    {hx : ‖x‖ = 1} {hy : ‖y‖ = 1} (i : Fin 3)
    (h : skyCode n x hx i = skyCode n y hy i) :
    |(x-y) i| ≤ 1/(n:ℝ) := by
  have a := (abs_le.mp ((spatial_abs x i).trans_eq hx)).1
  have b := (abs_le.mp ((spatial_abs y i).trans_eq hy)).1
  have h₁ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ x i+1) (Nat.cast_nonneg (α := ℝ) n))
  have h₂ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ y i+1) (Nat.cast_nonneg (α := ℝ) n))
  have h₃ := Nat.lt_floor_add_one ((x i+1)*n)
  have h₄ := Nat.lt_floor_add_one ((y i+1)*n)
  have eq : ⌊(x i+1)*n⌋₊ = ⌊(y i+1)*n⌋₊ := congrArg Fin.val h
  rw [eq] at h₁ h₃
  have hp : 0 < (n:ℝ) := by positivity
  change |x i-y i| ≤ _
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> linarith

theorem face_distance {x y : Spatial} {n : ℕ} (hn : 0 < n)
    {hx : ‖x‖ = 1} {hy : ‖y‖ = 1} (h : faceCode n x hx = faceCode n y hy) :
    ‖x-y‖^2 ≤ 1/(n:ℝ)^2 := by
  have hy' : 1/2 ≤ |y (faceIndex y hy)| := (axis_large y hy).choose_spec
  simp only [faceCode,Prod.mk.injEq] at h
  obtain ⟨hi,hs,h₁,h₂⟩ := h
  rw [← hi] at hy' hs h₁ h₂
  have hp : 0 < 5*n := by omega
  have ha : 0 ≤ x (faceIndex x hx) ↔ 0 ≤ y (faceIndex x hx) := by
    simpa using congrArg (fun b : Bool => b = true) hs
  refine (axis_distance (faceIndex x hx) hx hy (axis_large x hx).choose_spec
    hy' ha (face_coordinate hp _ h₁) (face_coordinate hp _ h₂)).trans ?_
  push_cast
  have ht : 0 < (n:ℝ) := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (n:ℝ)]

def faceAxis (n : ℕ) (i : FaceBin n) : Spatial := by
  classical
  exact if h : ∃ x : Spatial, ∃ hx : ‖x‖ = 1, faceCode n x hx = i then h.choose else pole

theorem face_unit (n : ℕ) (i : FaceBin n) : ‖faceAxis n i‖ = 1 := by
  unfold faceAxis
  split
  · rename_i h
    exact h.choose_spec.choose
  exact pole_norm

theorem face_cover {n : ℕ} (hn : 0 < n) (x : Spatial) (hx : ‖x‖ = 1) :
    ∃ i : FaceBin n, ‖x-faceAxis n i‖^2 ≤ 1/(n:ℝ)^2 := by
  have h : ∃ y : Spatial, ∃ hy : ‖y‖ = 1, faceCode n y hy = faceCode n x hx := ⟨x,hx,rfl⟩
  refine ⟨faceCode n x hx,?_⟩
  rw [show faceAxis n (faceCode n x hx) = h.choose by rw [faceAxis,dif_pos h]]
  obtain ⟨hy,he⟩ := h.choose_spec
  exact face_distance hn he.symm

#print axioms XuGap.face_count
#print axioms XuGap.face_coordinate
#print axioms XuGap.face_distance
#print axioms XuGap.face_unit
#print axioms XuGap.face_cover
end XuGap
