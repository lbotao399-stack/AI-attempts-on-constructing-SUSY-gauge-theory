import Board.Limit
import Board.Tiling

/-!
# The word of a tiling

A piece is a word in the cell 0 with a kind. `tileWord` puts the pieces of a tiling in the cells of the torus. Cyclic shifts and reflections of the
tiling are cyclic shifts and reflections of the word.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

/-- The vector `ℓ n`. -/
def vec (ℓ : ℝ) (n : Fin 4 → ℤ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => ℓ * n μ

theorem vec_apply (ℓ : ℝ) (n : Fin 4 → ℤ) (μ : Fin 4) : vec ℓ n μ = ℓ * n μ := rfl

theorem shiftM_shiftM (u v : E4) (p : Mark) : shiftM u (shiftM v p) = shiftM (u + v) p := by
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  show p.2 (x - u - v) = p.2 (x - (u + v))
  rw [sub_sub]

theorem shiftM_zero (p : Mark) : shiftM 0 p = p := Prod.ext rfl (SchwartzMap.ext fun x => congrArg p.2 (sub_zero x))

/-- A word in the cell 0 is moved to the cell `n`. -/
def place (ℓ : ℝ) (n : Fin 4 → ℤ) (w : Word) : Word := w.map (shiftM (vec ℓ n))

/-- The reflection of the cell 0. -/
def turn (θ : Fin 4 → Label → Label) (ℓ : ℝ) (μ : Fin 4) (w : Word) : Word :=
  (reflW θ μ w).map (shiftM (vec ℓ fun ν => if ν = μ then 1 else 0))

theorem refl_place (θ : Fin 4 → Label → Label) (ℓ : ℝ) (μ : Fin 4) (n : Fin 4 → ℤ) (w : Word) :
    reflW θ μ (place ℓ n w) = place ℓ (flipCell μ n) (turn θ ℓ μ w) := by
  unfold place turn reflW
  simp only [List.map_reverse, List.map_map]
  refine congrArg _ (List.map_congr_left fun p _ => ?_)
  simp only [comp_apply]
  rw [shiftM_shiftM]
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  show star (p.2 (BoundsSplit.flip μ x - vec ℓ n)) = star (p.2 (BoundsSplit.flip μ (x - (vec ℓ (flipCell μ n) + vec ℓ fun ν => if ν = μ then 1 else 0))))
  congr 2
  ext ν
  simp only [PiLp.sub_apply, PiLp.add_apply, flip_apply, vec_apply, flipCell]
  split <;> push_cast <;> ring

variable {T : Type}

/-- A piece: a kind and a word. No kind means no fields. -/
abbrev Piece (T : Type) := Option T × Word

/-- The reflection of a piece. -/
def turnP (θ : Fin 4 → Label → Label) (ℓ : ℝ) (μ : Fin 4) (x : Piece T) : Piece T := (x.1, turn θ ℓ μ x.2)

/-- The word of a tiling. -/
def tileWord (ℓ : ℝ) (H : ℕ) (a : (Fin 4 → ℤ) → Piece T) : Word := (grid H).toList.flatMap fun n => place ℓ n (a n).2

theorem coe_flatMap {ι : Type*} (s : Finset ι) (f : ι → Word) : ((s.toList.flatMap f : Word) : Multiset Mark) = ∑ n ∈ s, (f n : Multiset Mark) := by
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
  have := Int.emod_add_ediv (n μ + H) (2 * H)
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
theorem tileWord_shift {tr : Trajectory} (D : Notes tr) {i H m : ℕ} (hH : 1 ≤ H) (hs : tr.side i = 2 * H * (2 * m * D.a₀)) {a : (Fin 4 → ℤ) → Piece T}
    (hper : ∀ n q : Fin 4 → ℤ, a (fun μ => n μ + 2 * H * q μ) = a n) (q : Fin 4 → ℤ) :
    ∃ (q' : Fin 4 → ℤ) (w : List (Mark × (Fin 4 → ℤ))), w.map Prod.fst = tileWord (2 * m * D.a₀) H a ∧
      (w.map (wrap D i q')).Perm (tileWord (2 * m * D.a₀) H fun n => a (n + q)) := by
  set ℓ := 2 * m * D.a₀ with hℓ
  let k : (Fin 4 → ℤ) → Fin 4 → ℤ := fun n μ => -(((n + -q) μ + H) / (2 * H))
  refine ⟨fun μ => 2 * m * -q μ, (grid H).toList.flatMap fun n => (place ℓ n (a n).2).map fun p => (p, k n), ?_, ?_⟩
  · unfold tileWord
    rw [List.map_flatMap]
    congr 1; funext n
    rw [List.map_map]; exact List.map_id _
  · rw [List.map_flatMap, ← Multiset.coe_eq_coe, tileWord, coe_flatMap, coe_flatMap,
      ← sum_rep hH (-q) fun n => ((place ℓ n (a (n + q)).2 : Word) : Multiset Mark)]
    refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
    have e1 : a (rep H (n + -q) + q) = a n := by
      rw [← hper n (k n), rep_eq]
      congr 1; funext μ
      simp only [Pi.add_apply, Pi.neg_apply, k]; ring
    rw [e1]
    unfold place
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [comp_apply, wrap]
    rw [shiftM_shiftM]
    congr 1
    ext μ
    rw [PiLp.add_apply, vec_apply, vec_apply, rep_eq]
    show D.a₀ * ((2 * m * -q μ : ℤ) : ℝ) + tr.side i * (k n μ : ℝ) + ℓ * n μ = ℓ * (((n + -q) μ + 2 * H * k n μ : ℤ) : ℝ)
    rw [hs, hℓ]
    simp only [Pi.add_apply, Pi.neg_apply]
    push_cast; ring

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

theorem up_above {H : ℕ} {ρ : Fin 4 → Piece T → Piece T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece T} {n : Fin 4 → ℤ} (h : n ∈ above H μ) :
    up H ρ μ a n = a n := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  exact if_pos (by rw [Int.emod_eq_of_lt h2 (by omega)]; exact this.2)

theorem mod_below {H : ℕ} {μ : Fin 4} {n : Fin 4 → ℤ} (h : n ∈ below H μ) : (H : ℤ) ≤ n μ % (2 * H) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  rw [← Int.add_emod_self_left (a := (2 * H : ℤ)), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem up_below {H : ℕ} {ρ : Fin 4 → Piece T → Piece T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece T} {n : Fin 4 → ℤ} (h : n ∈ below H μ) :
    up H ρ μ a n = ρ μ (a (flipCell μ n)) := if_neg (not_lt.2 (mod_below h))

theorem dn_below {H : ℕ} {ρ : Fin 4 → Piece T → Piece T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece T} {n : Fin 4 → ℤ} (h : n ∈ below H μ) :
    dn H ρ μ a n = a n := if_pos (mod_below h)

theorem dn_above {H : ℕ} {ρ : Fin 4 → Piece T → Piece T} {μ : Fin 4} {a : (Fin 4 → ℤ) → Piece T} {n : Fin 4 → ℤ} (h : n ∈ above H μ) :
    dn H ρ μ a n = ρ μ (a (flipCell μ n)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  have := mem_grid.1 h1 μ
  exact if_neg (by rw [Int.emod_eq_of_lt h2 (by omega)]; omega)

/-- The words of the two halves. -/
def upper (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) : Word := (above H μ).toList.flatMap fun n => place ℓ n (a n).2
def lower (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) : Word := (below H μ).toList.flatMap fun n => place ℓ n (a n).2

theorem coe_tileWord (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) :
    ((tileWord ℓ H a : Word) : Multiset Mark) = ∑ n ∈ below H μ, ((place ℓ n (a n).2 : Word) : Multiset Mark) +
      ∑ n ∈ above H μ, ((place ℓ n (a n).2 : Word) : Multiset Mark) := by
  rw [tileWord, coe_flatMap, add_comm, above, below, Finset.sum_filter_add_sum_filter_not]

theorem coe_reflW (θ : Fin 4 → Label → Label) (μ : Fin 4) (w : Word) :
    ((reflW θ μ w : Word) : Multiset Mark) = Multiset.mapAddMonoidHom (reflM θ μ) (w : Multiset Mark) := by
  unfold reflW
  rw [Multiset.coe_eq_coe.2 (List.reverse_perm _), Multiset.coe_mapAddMonoidHom, Multiset.map_coe]

theorem coe_reflW_flatMap (θ : Fin 4 → Label → Label) (ℓ : ℝ) (μ : Fin 4) (s : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → Piece T) :
    ((reflW θ μ (s.toList.flatMap fun n => place ℓ n (a n).2) : Word) : Multiset Mark) =
      ∑ n ∈ s, ((place ℓ (flipCell μ n) (turn θ ℓ μ (a n).2) : Word) : Multiset Mark) := by
  rw [coe_reflW, coe_flatMap, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← coe_reflW, refl_place]

theorem tileWord_split (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) : (tileWord ℓ H a).Perm (lower ℓ H μ a ++ upper ℓ H μ a) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, lower, upper, coe_flatMap, coe_flatMap]

theorem tileWord_up (θ : Fin 4 → Label → Label) (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) :
    (tileWord ℓ H (up H (turnP θ ℓ) μ a)).Perm (reflW θ μ (upper ℓ H μ a) ++ upper ℓ H μ a) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, upper, coe_reflW_flatMap, coe_flatMap]
  congr 1
  · rw [← sum_below H μ]
    exact Finset.sum_congr rfl fun n h => by rw [up_below h, flipCell_flipCell]; rfl
  · exact Finset.sum_congr rfl fun n h => by rw [up_above h]

theorem tileWord_dn (θ : Fin 4 → Label → Label) (ℓ : ℝ) (H : ℕ) (μ : Fin 4) (a : (Fin 4 → ℤ) → Piece T) :
    (tileWord ℓ H (dn H (turnP θ ℓ) μ a)).Perm (lower ℓ H μ a ++ reflW θ μ (lower ℓ H μ a)) := by
  rw [← Multiset.coe_eq_coe, coe_tileWord ℓ H μ, ← Multiset.coe_add, lower, coe_reflW_flatMap, coe_flatMap]
  congr 1
  · exact Finset.sum_congr rfl fun n h => by rw [dn_below h]
  · rw [← sum_above H μ]
    exact Finset.sum_congr rfl fun n h => by rw [dn_above h, flipCell_flipCell]; rfl

end Board
