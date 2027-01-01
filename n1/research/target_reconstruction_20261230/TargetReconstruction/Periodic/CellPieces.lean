import TargetReconstruction.Periodic.CellTiling
import TargetReconstruction.Periodic.CellUnit

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Cell
open Function

variable {Λ : Type}

def box (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun μ => Finset.Ico (lo μ) (lo μ + b μ)

theorem mem_box {lo : Fin 4 → ℤ} {b : Fin 4 → ℕ} {n : Fin 4 → ℤ} :
    n ∈ box lo b ↔ ∀ μ, lo μ ≤ n μ ∧ n μ < lo μ + b μ := by
  simp [box]

/-- All cells of the torus, which has `2H` cells on each axis. -/
def grid (H : ℕ) : Finset (Fin 4 → ℤ) := box (fun _ => -(H : ℤ)) fun _ => 2 * H


/-- The vector `ℓ n`. -/
def vec (ℓ : ℝ) (n : Fin 4 → ℤ) : Space := WithLp.toLp 2 fun μ => ℓ * n μ

theorem vec_apply (ℓ : ℝ) (n : Fin 4 → ℤ) (μ : Fin 4) : vec ℓ n μ = ℓ * n μ := rfl

theorem shiftM_shiftM (u v : Space) (p : (Λ × Test)) : shiftM u (shiftM v p) = shiftM (u + v) p := by
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  show p.2 (x - u - v) = p.2 (x - (u + v))
  rw [sub_sub]

theorem shiftM_zero (p : (Λ × Test)) : shiftM 0 p = p := Prod.ext rfl (SchwartzMap.ext fun x => congrArg p.2 (sub_zero x))

/-- A word in the cell 0 is moved to the cell `n`. -/
def place (ℓ : ℝ) (n : Fin 4 → ℤ) (w : Word Λ) : Word Λ := w.map (shiftM (vec ℓ n))

/-- The reflection of the cell 0. -/
def turn (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (μ : Fin 4) (w : Word Λ) : Word Λ :=
  (reflW θ μ w).map (shiftM (vec ℓ fun ν => if ν = μ then 1 else 0))

theorem refl_place (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (μ : Fin 4) (n : Fin 4 → ℤ) (w : Word Λ) :
    reflW θ μ (place ℓ n w) = place ℓ (flipCell μ n) (turn θ ℓ μ w) := by
  unfold place turn reflW
  simp only [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  rw [shiftM_shiftM]
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  show star (p.2 (mirror μ x - vec ℓ n)) = star (p.2 (mirror μ (x - (vec ℓ (flipCell μ n) + vec ℓ fun ν => if ν = μ then 1 else 0))))
  congr 2
  ext ν
  simp only [PiLp.sub_apply, PiLp.add_apply, mirror_apply, vec_apply, flipCell]
  split <;> push_cast <;> ring

variable {T : Type}

/-- A piece: a kind and a word. No kind means no fields. -/
abbrev Piece (Λ T : Type) := Option T × Word Λ

/-- The reflection of a piece. -/
def turnP (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (μ : Fin 4) (x : Piece Λ T) : Piece Λ T := (x.1, turn θ ℓ μ x.2)

/-- The word of a tiling. -/
def tileWord (ℓ : ℝ) (H : ℕ) (a : (Fin 4 → ℤ) → Piece Λ T) : Word Λ := (grid H).toList.flatMap fun n => place ℓ n (a n).2

theorem coe_flatMap {ι : Type*} (s : Finset ι) (f : ι → Word Λ) : ((s.toList.flatMap f : Word Λ) : Multiset (Λ × Test)) = ∑ n ∈ s, (f n : Multiset (Λ × Test)) := by
  rw [← Multiset.coe_bind, Finset.coe_toList]; rfl

theorem mem_grid {H : ℕ} {n : Fin 4 → ℤ} : n ∈ grid H ↔ ∀ μ, -(H : ℤ) ≤ n μ ∧ n μ < H := by
  rw [grid, mem_box]
  refine forall_congr' fun μ => ?_
  push_cast
  constructor <;> intro h <;> constructor <;> omega

/-- The cell of the torus that differs from `n` by periods. -/
def rep (H : ℕ) (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => (n μ + H) % (2 * H) - H

theorem rep_mem {H : ℕ} (hH : 1 ≤ H) (n : Fin 4 → ℤ) : rep H n ∈ grid H := mem_grid.2 fun μ => by
  have h1 := Int.emod_nonneg (n μ + H) (show (2 * H : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (n μ + H) (show (0 : ℤ) < 2 * H by omega)
  unfold rep; omega

theorem rep_eq (H : ℕ) (n : Fin 4 → ℤ) : rep H n = fun μ => n μ + 2 * H * -((n μ + H) / (2 * H)) := by
  funext μ
  have := Int.emod_add_mul_ediv (n μ + H) (2 * H)
  unfold rep; linarith

theorem rep_of_mem {H : ℕ} {n : Fin 4 → ℤ} (h : n ∈ grid H) : rep H n = n := by
  funext μ
  have := mem_grid.1 h μ
  unfold rep
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring

theorem rep_per {H : ℕ} (n q : Fin 4 → ℤ) : rep H (fun μ => n μ + 2 * H * q μ) = rep H n := by
  funext μ
  unfold rep
  rw [show n μ + 2 * H * q μ + (H : ℤ) = n μ + H + 2 * H * q μ by ring, Int.add_mul_emod_self_left]

/-- Cyclic shifts are bijections of the cells of the torus. -/
theorem sum_rep {M : Type*} [AddCommMonoid M] {H : ℕ} (hH : 1 ≤ H) (q : Fin 4 → ℤ) (g : (Fin 4 → ℤ) → M) :
    ∑ n ∈ grid H, g (rep H (n + q)) = ∑ n ∈ grid H, g n := by
  have inv : ∀ (q : Fin 4 → ℤ), ∀ n ∈ grid H, rep H (rep H (n + q) + -q) = n := fun q n hn => by
    rw [rep_eq H (n + q)]
    rw [show ((fun μ => (n + q) μ + 2 * H * -(((n + q) μ + H) / (2 * H))) + -q : Fin 4 → ℤ) =
      fun μ => n μ + 2 * H * (fun μ => -(((n + q) μ + H) / (2 * H)) : Fin 4 → ℤ) μ by
        funext μ; simp only [Pi.add_apply, Pi.neg_apply]; ring, rep_per, rep_of_mem hn]
  refine Finset.sum_nbij' (fun n => rep H (n + q)) (fun n => rep H (n + -q)) (fun n _ => rep_mem hH _) (fun n _ => rep_mem hH _)
    (inv q) (fun n hn => ?_) fun n _ => rfl
  have := inv (-q) n hn
  rwa [neg_neg] at this

/-- A cyclic shift of a tiling. The fields of the word move by one vector and by periods. -/
theorem tileWord_shift {d ℓ : ℝ} {H : ℕ} (hH : 1 ≤ H) (hs : d = 2 * H * ℓ)
    {a : (Fin 4 → ℤ) → Piece Λ T}
    (hper : ∀ n q : Fin 4 → ℤ, a (fun μ => n μ + 2 * H * q μ) = a n) (q : Fin 4 → ℤ) :
    ∃ w', List.Forall₂ (fun e e' => ∃ k : Fin 4 → ℤ,
      ShiftOf (vec ℓ (-q) + d • (WithLp.toLp 2 fun μ => (k μ : ℝ))) e e')
      (tileWord ℓ H a) w' ∧ w'.Perm (tileWord ℓ H fun n => a (n + q)) := by
  let k : (Fin 4 → ℤ) → Fin 4 → ℤ := fun n μ => -(((n + -q) μ + H) / (2 * H))
  refine ⟨(grid H).toList.flatMap fun n => place ℓ (rep H (n + -q)) (a n).2, ?_, ?_⟩
  · unfold tileWord
    induction (grid H).toList with
    | nil => exact .nil
    | cons n ns ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      unfold place
      induction (a n).2 with
      | nil => exact ih
      | cons p ps ih' =>
        refine .cons ⟨k n, rfl, fun x => ?_⟩ ih'
        simp only [shiftM, shift_apply]
        congr 1
        ext μ
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, vec_apply, rep_eq,
          smul_eq_mul, k, hs, Pi.neg_apply, Pi.add_apply]
        push_cast
        ring
  · rw [← Multiset.coe_eq_coe, tileWord, coe_flatMap, coe_flatMap,
      ← sum_rep hH (-q) fun n => ((place ℓ n (a (n + q)).2 : Word Λ) : Multiset (Λ × Test))]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e1 : a (rep H (n + -q) + q) = a n := by
      rw [← hper n (k n), rep_eq]
      congr 1
      funext μ
      simp only [Pi.add_apply, Pi.neg_apply, k]
      ring
    rw [e1]

/-- The cells above and below the plane 0. -/
def above (H : ℕ) (μ : Fin 4) : Finset (Fin 4 → ℤ) := (grid H).filter fun n => 0 ≤ n μ
def below (H : ℕ) (μ : Fin 4) : Finset (Fin 4 → ℤ) := (grid H).filter fun n => ¬0 ≤ n μ

theorem flipCell_flipCell (μ : Fin 4) (n : Fin 4 → ℤ) : flipCell μ (flipCell μ n) = n := by
  funext ν; simp only [flipCell]; split <;> ring

theorem flipCell_above {H : ℕ} {μ : Fin 4} {n : Fin 4 → ℤ} (h : n ∈ above H μ) : flipCell μ n ∈ below H μ := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  refine Finset.mem_filter.2 ⟨mem_grid.2 fun ν => ?_, ?_⟩
  · have := mem_grid.1 h1 ν
    simp only [flipCell]; split <;> omega
  · simp only [flipCell, if_true]; omega

theorem flipCell_below {H : ℕ} {μ : Fin 4} {n : Fin 4 → ℤ} (h : n ∈ below H μ) : flipCell μ n ∈ above H μ := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  refine Finset.mem_filter.2 ⟨mem_grid.2 fun ν => ?_, ?_⟩
  · have := mem_grid.1 h1 ν
    simp only [flipCell]; split <;> omega
  · simp only [flipCell, if_true]; omega

theorem sum_above {M : Type*} [AddCommMonoid M] (H : ℕ) (μ : Fin 4) (g : (Fin 4 → ℤ) → M) :
    ∑ n ∈ above H μ, g (flipCell μ n) = ∑ n ∈ below H μ, g n :=
  Finset.sum_nbij' (flipCell μ) (flipCell μ) (fun _ => flipCell_above) (fun _ => flipCell_below) (fun n _ => flipCell_flipCell μ n)
    (fun n _ => flipCell_flipCell μ n) fun _ _ => rfl

theorem sum_below {M : Type*} [AddCommMonoid M] (H : ℕ) (μ : Fin 4) (g : (Fin 4 → ℤ) → M) :
    ∑ n ∈ below H μ, g (flipCell μ n) = ∑ n ∈ above H μ, g n :=
  Finset.sum_nbij' (flipCell μ) (flipCell μ) (fun _ => flipCell_below) (fun _ => flipCell_above) (fun n _ => flipCell_flipCell μ n)
    (fun n _ => flipCell_flipCell μ n) fun _ _ => rfl

theorem up_above {H : ℕ} {ρ : Fin 4 → Piece Λ T → Piece Λ T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece Λ T} {n : Fin 4 → ℤ} (h : n ∈ above H μ) :
    up H ρ μ a n = a n := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  exact if_pos (by rw [Int.emod_eq_of_lt h2 (by omega)]; exact this.2)

theorem mod_below {H : ℕ} {μ : Fin 4} {n : Fin 4 → ℤ} (h : n ∈ below H μ) : (H : ℤ) ≤ n μ % (2 * H) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  rw [← Int.add_emod_left (a := (2 * H : ℤ)), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem up_below {H : ℕ} {ρ : Fin 4 → Piece Λ T → Piece Λ T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece Λ T} {n : Fin 4 → ℤ} (h : n ∈ below H μ) :
    up H ρ μ a n = ρ μ (a (flipCell μ n)) := if_neg (not_lt.2 (mod_below h))

theorem dn_below {H : ℕ} {ρ : Fin 4 → Piece Λ T → Piece Λ T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece Λ T} {n : Fin 4 → ℤ} (h : n ∈ below H μ) :
    dn H ρ μ a n = a n := if_pos (mod_below h)

theorem dn_above {H : ℕ} {ρ : Fin 4 → Piece Λ T → Piece Λ T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece Λ T} {n : Fin 4 → ℤ} (h : n ∈ above H μ) :
    dn H ρ μ a n = ρ μ (a (flipCell μ n)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  exact if_neg (by rw [Int.emod_eq_of_lt h2 (by omega)]; omega)

/-- The words of the two halves. -/
def upper (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) : Word Λ := (above H μ).toList.flatMap fun n => place ℓ n (a n).2
def lower (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) : Word Λ := (below H μ).toList.flatMap fun n => place ℓ n (a n).2

theorem coe_tileWord (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) :
    ((tileWord ℓ H a : Word Λ) : Multiset (Λ × Test)) = ∑ n ∈ below H μ, ((place ℓ n (a n).2 : Word Λ) : Multiset (Λ × Test)) +
      ∑ n ∈ above H μ, ((place ℓ n (a n).2 : Word Λ) : Multiset (Λ × Test)) := by
  rw [tileWord, coe_flatMap, add_comm, above, below, Finset.sum_filter_add_sum_filter_not]

theorem coe_reflW (θ : Fin 4 → Λ → Λ) (μ : Fin 4) (w : Word Λ) :
    ((reflW θ μ w : Word Λ) : Multiset (Λ × Test)) = Multiset.mapAddMonoidHom (reflM θ μ) (w : Multiset (Λ × Test)) := by
  unfold reflW
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_coe]

theorem coe_reflW_flatMap (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (μ : Fin 4) (s : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → Piece Λ T) :
    ((reflW θ μ (s.toList.flatMap fun n => place ℓ n (a n).2) : Word Λ) : Multiset (Λ × Test)) =
      ∑ n ∈ s, ((place ℓ (flipCell μ n) (turn θ ℓ μ (a n).2) : Word Λ) : Multiset (Λ × Test)) := by
  rw [coe_reflW, coe_flatMap, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← coe_reflW, refl_place]

theorem tileWord_split (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) : (tileWord ℓ H a).Perm (lower ℓ H μ a ++ upper ℓ H μ a) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, lower, upper, coe_flatMap, coe_flatMap]

theorem tileWord_up (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) :
    (tileWord ℓ H (up H (turnP θ ℓ) μ a)).Perm (reflW θ μ (upper ℓ H μ a) ++ upper ℓ H μ a) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, upper, coe_reflW_flatMap, coe_flatMap]
  congr 1
  · rw [← sum_below H μ]
    exact Finset.sum_congr rfl fun n h => by rw [up_below h, flipCell_flipCell]; rfl
  · exact Finset.sum_congr rfl fun n h => by rw [up_above h]

theorem tileWord_dn (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece Λ T) :
    (tileWord ℓ H (dn H (turnP θ ℓ) μ a)).Perm (lower ℓ H μ a ++ reflW θ μ (lower ℓ H μ a)) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, lower, coe_reflW_flatMap, coe_flatMap]
  congr 1
  · exact Finset.sum_congr rfl fun n h => by rw [dn_below h]
  · rw [← sum_above H μ]
    exact Finset.sum_congr rfl fun n h => by rw [dn_above h, flipCell_flipCell]; rfl

end Cell
end
end TargetReconstruction.Periodic
