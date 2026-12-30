import Shell.Rotate

/-! # The coefficient of `φφ` is asymptotically neutral and closed: `ShellLimit`

* Charge: `φ` changes its sign under the charge modulo four, so the pair is neutral, and all words are invariant.
* Closed: the total variation of a word is zero. In the word `φ φ l` only the factors of `l` are varied, because `φ` is closed and even. So the sum
  of the expansions over the varied words `w` of `l` leaves `Σ_w ω(D w)`, and this is minus the word with the variation of `D`, up to `D - par D`. -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4 SL2 M2 euc)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum varied)
open LatticeDag.Xi (Small Radial PhiExpansion)

namespace Shell

variable {T : Theory} {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L} {r : ℕ → ℝ} {χ₁ χ₂ ψ : Test} {h₁ h₂ e : ℕ → E4 → Test} {D : ℕ → T.L}

theorem Shells.ch_van (S : Shells T ω ch r χ₁ χ₂ ψ h₁ h₂ e D) : Van ω e fun j => ch (D j) - D j := by
  intro l' K hK hl hd
  let l : Word T.L := l'.map fun p => ((ch ^ 3) p.1, p.2)
  have tl : tests l = tests l' := by simp [l, tests, Function.comp_def]
  have back : (l.map fun p => (ch p.1, p.2)) = l' := by
    simp only [l, List.map_map]
    conv_rhs => rw [← List.map_id l']
    refine List.map_congr_left fun p _ => ?_
    have : ch ((ch ^ 3) p.1) = p.1 := by rw [← Module.End.mul_apply, ← pow_succ', S.vac.four.order]; rfl
    simp [this]
  have inv := S.vac.four.invariant
  have E1 := S.err l' K hK hl hd
  have E2 := S.err l K hK (tl ▸ hl) (tl ▸ hd)
  refine (E1.sub E2).congr ?_
  filter_upwards [S.beside hl hK hd, S.beside₂ hl hK hd] with j a1 a2 z hz
  have w0 := inv l (tl ▸ hl)
  rw [back] at w0
  have w1 := inv ((T.φ, h₁ j z) :: (T.φ, h₂ j z) :: l) (by have := a2 z hz; rw [← tl] at this; exact this)
  have w3 := inv ((D j, e j z) :: l) (by have := a1 z hz; rw [← tl] at this; exact this)
  simp only [List.map_cons, back, S.vac.four.φ] at w1 w3
  have R := S.vac.rules
  have m1 := R.smul [] ((-T.φ, h₂ j z) :: l') T.φ (-1) (h₁ j z) (a2 z hz)
  have m2 := R.smul [(T.φ, h₁ j z)] l' T.φ (-1) (h₂ j z) (a2 z hz)
  simp only [neg_smul, one_smul, List.nil_append, List.singleton_append] at m1 m2
  have w4 := (first_linear (sepA_eq ▸ S.vac.rules) (l := l') (f := e j z) (sepA_iff.1 (a1 z hz))).map_sub (ch (D j)) (D j)
  simp only [Err]
  rw [w4, ← w0, ← w3, ← w1, m1, m2]
  ring

/-! ## The varied words -/

/-- The words in which one factor is varied, with the parity signs of the earlier factors. -/
def vary (δ : Module.End ℂ T.L) : Word T.L → List (Word T.L)
  | [] => []
  | (V, g) :: l => ((δ V, g) :: l) :: (vary δ l).map fun w => (T.par V, g) :: w

theorem varied_eq (δ : Module.End ℂ T.L) (ω : Word T.L → ℂ) : ∀ (l pre : Word T.L), varied δ ω pre l = ((vary δ l).map fun w => ω (pre ++ w)).sum
  | [], _ => rfl
  | (V, g) :: l, pre => by
    rw [varied, varied_eq δ ω l]
    simp [vary, Function.comp_def]

theorem tests_vary {δ : Module.End ℂ T.L} : ∀ {l w : Word T.L}, w ∈ vary δ l → tests w = tests l
  | [], _, h => by simp [vary] at h
  | (V, g) :: l, w, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      change g :: tests u = g :: tests l
      rw [tests_vary hu]

theorem list_mul {ι : Type*} (l : List ι) (c : ℂ) (f : ι → ℂ) : (l.map fun i => c * f i).sum = c * (l.map f).sum := List.sum_map_mul_left l f c

theorem list_sub {ι : Type*} (f g : ι → ℂ) : ∀ l : List ι, (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | i :: l => by simp only [List.map_cons, List.sum_cons, list_sub f g l]; ring

theorem Shells.closed_van (S : Shells T ω ch r χ₁ χ₂ ψ h₁ h₂ e D) : Van ω e fun j => T.δb 0 (D j) := by
  intro l K hK hl hd
  let W := vary (T.δb 0) l
  have tw {w : Word T.L} (h : w ∈ W) : tests w = tests l := tests_vary h
  have par_van := S.rot_van (A := -1) (B := -1) LatticeDag.Xi.neg_one_unitary LatticeDag.Xi.neg_one_unitary
  have E1 : Fade (fun j z => (W.map fun w => Err ω h₁ h₂ e D w j z).sum) K :=
    Fade.list_sum (F := fun w j z => Err ω h₁ h₂ e D w j z) W fun w hw => S.err w K hK (tw hw ▸ hl) (tw hw ▸ hd)
  have E2 : Fade (fun j z => (W.map fun w => ω ((T.rot (-1, -1) (D j) - D j, e j z) :: w)).sum) K :=
    Fade.list_sum (F := fun w j z => ω ((T.rot (-1, -1) (D j) - D j, e j z) :: w)) W fun w hw => par_van w K hK (tw hw ▸ hl) (tw hw ▸ hd)
  refine (E1.sub E2).congr ?_
  have tot := (S.vac.fluxb 0).total
  have pφ : T.par T.φ = T.φ := (S.lab.multiplet.φ_scalar _).1
  have cφ : T.δb 0 T.φ = 0 := (S.lab.multiplet.chiral 0).1
  filter_upwards [S.beside hl hK hd, S.beside₂ hl hK hd] with j a1 a2 z hz
  have t0 := tot l hl
  have t1 := tot ((T.φ, h₁ j z) :: (T.φ, h₂ j z) :: l) (a2 z hz)
  have t2 := tot ((D j, e j z) :: l) (a1 z hz)
  have z1 : ω ((0, h₁ j z) :: (T.φ, h₂ j z) :: l) = 0 := (first_linear (sepA_eq ▸ S.vac.rules) (sepA_iff.1 (a2 z hz))).map_zero
  have z2 : ω ((T.φ, h₁ j z) :: (0, h₂ j z) :: l) = 0 := by
    have := S.vac.rules.smul [(T.φ, h₁ j z)] l 0 0 (h₂ j z) (a2 z hz)
    simpa using this
  simp only [varied_eq, vary, List.nil_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, pφ, cφ, z1, z2, zero_add] at t0 t1 t2
  have lin (w : Word T.L) (hw : w ∈ W) : ω ((T.rot (-1, -1) (D j) - D j, e j z) :: w) = ω ((T.par (D j), e j z) :: w) - ω ((D j, e j z) :: w) :=
    (first_linear (sepA_eq ▸ S.vac.rules) (sepA_iff.1 (by rw [tw hw]; exact a1 z hz))).map_sub _ _
  rw [List.map_congr_left lin]
  simp only [Err]
  rw [list_sub, list_sub, list_sub, list_mul, t0, t1]
  linear_combination -t2

/-- **The leaf `ShellLimit`.** -/
theorem shellLimit : LatticeDag.Xi.ShellLimit := by
  intro T ω ch lab vac r r0 rl χ₁ χ₂ ψ sep cψ rad₁ rad₂ rad one D dim ex
  obtain ⟨h₁, h₂, e, S⟩ := exists_shells lab vac r0 rl sep cψ rad₁ rad₂ rad one dim ex
  refine ⟨fun A B uA uB => S.small (n := 12) (fun j => ?_) (S.rot_van uA uB), S.small (n := 12) (fun j => ?_) S.ch_van,
    S.small (n := 13) (fun j => (lab.charges.δ_dim 0 12 _ (dim j)).2) S.closed_van⟩
  · exact (T.dim 12).sub_mem (lab.rotations.rot_dim _ _ _ (dim j)) (dim j)
  · exact (T.dim 12).sub_mem (vac.four.dim _ _ (dim j)) (dim j)

end Shell
