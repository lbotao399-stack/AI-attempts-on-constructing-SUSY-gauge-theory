import Paper.GaugeCurl

/-! # The bound on the links inside the cells and on the links between them -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The curls and the error from the curvature. -/
def load (ε : ℝ) (U : GaugeField N) (X : Links N) (x : Lattice N) : ℝ := curls U X x+2*ε*nearby X x
section
variable {ε : ℝ} {U : GaugeField N} (X : Links N)
lemma load_nonneg (e0 : 0 ≤ ε) (x) : 0 ≤ load ε U X x := add_nonneg (curls_nonneg U X x) (mul_nonneg (by positivity) (nearby_nonneg X x))
/-- The links inside the cells. -/
lemma inner_bound {b : ℕ} (hb : 0<b) (i : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (ε : ℝ) (U : GaugeField N) (X : Links N), 0 ≤ ε → Small ε U →
    ell (inner b X i) ≤ C*(ell (load ε U X)+2*ell (tree b X)) := by
  obtain ⟨C,C0,H⟩ := sweep hb (i.val+1)
  refine ⟨C,C0,fun N hN ε U X e0 h => ?_⟩
  have g0 : ∀ x, 0 ≤ load ε U X x+(tree b X x+tree b X (x+unitStep i)) := fun x => add_nonneg (load_nonneg X e0 x) (add_nonneg (tree_nonneg X x b) (tree_nonneg X _ b))
  refine (H N hN (inner b X i) (fun x => load ε U X x+(tree b X x+tree b X (x+unitStep i))) (fun x => inner_nonneg X x b i) g0 (fun x z => ?_) fun x j m t => ?_).trans
    (mul_le_mul_of_nonneg_left ((ell_add _ _).trans ?_) C0)
  · unfold inner; split_ifs with c
    · have := le_tree X x (b:=b) (i:=i) ⟨c,fun j l => z j (by omega)⟩
      linarith [load_nonneg (U:=U) X e0 x,tree_nonneg X (x+unitStep i) b]
    · exact g0 x
  · have n : i ≠ j := fun q => by rw [q] at m; omega
    unfold inner; rw [offset_other x n]; split_ifs with c
    · have p := parallel h X n x
      have t1 := le_tree X x t
      have t2 := le_tree X (x+unitStep i) (b:=b) (i:=j) ⟨by rw [offset_other x n.symm]; exact t.1,fun k l => by
        rw [offset_other x (by intro q; rw [q] at l; omega)]; exact t.2 k l⟩
      have r := norm_le_norm_sub_add (turn (U (x,j)) (X (x+unitStep j,i))) (X (x,i))
      rw [turn_norm] at r
      unfold load; linarith
    · rw [zero_add]; exact g0 x
  · have := ell_add (tree b X) fun x => tree b X (x+unitStep i)
    rw [ell_shift (tree b X)] at this; linarith
/-- Conjugation as a homomorphism. -/
def turnHom : SU2 →* (Two ≃ₗᵢ[ℝ] Two) where
  toFun g := LinearIsometryEquiv.mk
    ({ toFun := turn g
       invFun := turn g⁻¹
       map_add' := turn_add g
       map_smul' := fun c v => by simp [turn]
       left_inv := fun v => by rw [← turn_mul,inv_mul_cancel,turn_one]
       right_inv := fun v => by rw [← turn_mul,mul_inv_cancel,turn_one] }) (turn_norm g)
  map_one' := by ext1 v; exact turn_one v
  map_mul' g h := by ext1 v; exact turn_mul g h v
/-- The last link in direction `i` before the next cell, transported to `x` along the line. -/
def last (b : ℕ) (U : GaugeField N) (X : Links N) (i : Fin 4) (x : Lattice N) : Two :=
  turn (line U x i (b-1-offset b x i)) (X (x+(b-1-offset b x i) • unitStep i,i))
lemma line_front {G : Type*} [Group G] (W : Lattice N × Fin 4 → G) (x : Lattice N) (i : Fin 4) : ∀ k, line W x i (k+1)=W (x,i)*line W (x+unitStep i) i k
  | 0 => by simp [line]
  | k+1 => by
    rw [line,line_front W x i k,line,mul_assoc]
    congr 4; rw [succ_nsmul]; abel
/-- The part of the slope that comes from the position `k` on the line. -/
def rung (b : ℕ) (ε : ℝ) (U : GaugeField N) (X : Links N) (i j : Fin 4) (w : Lattice N) : ℝ := (b+1)*load ε U X w+(inner b X j w+inner b X j (w+unitStep i))
lemma rung_nonneg {b : ℕ} (e0 : 0 ≤ ε) (i j w) : 0 ≤ rung b ε U X i j w :=
  add_nonneg (mul_nonneg (by positivity) (load_nonneg X e0 w)) (add_nonneg (inner_nonneg X _ b j) (inner_nonneg X _ b j))
lemma offset_line {b : ℕ} (x : Lattice N) {i j : Fin 4} (n : j ≠ i) : ∀ k : ℕ, offset b (x+k • unitStep i) j=offset b x j
  | 0 => by simp
  | k+1 => by rw [succ_nsmul,← add_assoc,offset_other _ n,offset_line x n k]
/-- Along the tree the last links change little. -/
lemma last_step {b : ℕ} (hb : 0<b) (hN : b ∣ N.val) (e0 : 0 ≤ ε) (h : Small ε U) (i j : Fin 4) (x : Lattice N) (t : TreeLink b x j) :
    ‖turn (U (x,j)) (last b U X i (x+unitStep j))-last b U X i x‖ ≤ ∑ k ∈ Finset.range b, rung b ε U X i j (x+k • unitStep i) := by
  have s0 : 0 ≤ ∑ k ∈ Finset.range b, rung b ε U X i j (x+k • unitStep i) := Finset.sum_nonneg fun k _ => rung_nonneg X e0 _ _ _
  by_cases n : i=j
  · subst n
    have o := offset_next hb hN x i t.1
    have t1 := t.1
    obtain ⟨m,hm⟩ : ∃ m, b-1-offset b x i=m+1 := ⟨b-1-offset b x i-1,by omega⟩
    have hm' : b-1-offset b (x+unitStep i) i=m := by omega
    have e : turn (U (x,i)) (last b U X i (x+unitStep i))=last b U X i x := by
      unfold last; rw [hm,hm',← turn_mul,line_front]; congr 3; rw [succ_nsmul]; abel
    rw [e,sub_self,norm_zero]; exact s0
  · have o : offset b (x+unitStep j) i=offset b x i := offset_other x n
    unfold last; rw [o]
    set k := b-1-offset b x i with hk
    have kb : k<b := by omega
    set w := x+k • unitStep i with hw
    have a : x+unitStep j+k • unitStep i=w+unitStep j := by rw [hw]; abel
    rw [a,← turn_mul]
    have c1 := turn_near (U (x,j)*line U (x+unitStep j) i k) (line U x i k*U (w,j)) (X (w+unitStep j,i))
    have c2 := line_step h i j x k
    have c3 : ‖turn (line U x i k*U (w,j)) (X (w+unitStep j,i))-turn (line U x i k) (X (w,i))‖ ≤
        curls U X w+2*ε*nearby X w+‖X (w+unitStep i,j)‖+‖X (w,j)‖ := by
      rw [turn_mul,← turn_sub,turn_norm]; exact parallel h X n w
    have o1 : offset b w j+1<b := by rw [hw,offset_line x (Ne.symm n)]; exact t.1
    have i1 : ‖X (w,j)‖=inner b X j w := by unfold inner; rw [if_pos o1]
    have i2 : ‖X (w+unitStep i,j)‖=inner b X j (w+unitStep i) := by unfold inner; rw [if_pos (by rw [offset_other w (Ne.symm n)]; exact o1)]
    have kb' : (k:ℝ) ≤ b := by exact_mod_cast kb.le
    have c4 : 2*‖(U (x,j)*line U (x+unitStep j) i k).val-(line U x i k*U (w,j)).val‖*‖X (w+unitStep j,i)‖ ≤ b*(2*ε*nearby X w) := by
      calc _ ≤ 2*(b*ε)*nearby X w := by
            have := le_nearby' X w i j
            have := nearby_nonneg X w
            gcongr
            exact c2.trans (by gcongr)
        _ = _ := by ring
    refine le_trans ?_ (Finset.single_le_sum (f:=fun k => rung b ε U X i j (x+k • unitStep i)) (fun k _ => rung_nonneg X e0 _ _ _) (Finset.mem_range.mpr kb))
    rw [← hw]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (turn (line U x i k*U (w,j)) (X (w+unitStep j,i))) _).trans ?_
    unfold rung load
    have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (curls_nonneg U X w)
    rw [i1,i2] at c3
    linarith
/-- The mean of the last links is the average up to the links inside the cells. -/
lemma last_mean {b : ℕ} (hb : 0<b) (hN : b ∣ N.val) (i : Fin 4) (y : Lattice N) :
    ‖cellMean b (fun e => turnHom (U e)) (last b U X i) y‖ ≤ ‖average b U X y i‖+∑ d : Fin 4 → Fin b, ∑ k ∈ Finset.range b, inner b X i (y+cellPoint d+k • unitStep i) := by
  have b0 : (1:ℝ) ≤ b := by exact_mod_cast hb
  by_cases h : ∀ j, offset b y j=0
  swap
  · unfold cellMean; rw [if_neg h,norm_zero]
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun k _ => inner_nonneg X _ b i)
  have key : ∀ d : Fin 4 → Fin b, ‖∑ k ∈ Finset.range b, turn (frame b U (y+cellPoint d)*line U (y+cellPoint d) i k) (X (y+cellPoint d+k • unitStep i,i))-
      turn (frame b U (y+cellPoint d)) (last b U X i (y+cellPoint d))‖ ≤ ∑ k ∈ Finset.range b, inner b X i (y+cellPoint d+k • unitStep i) := fun d => by
    set x := y+cellPoint d with hx
    have o : offset b x i=d i := point_offset hN y h d i
    have dl := (d i).isLt
    set m := b-1-offset b x i with hm
    have mb : m ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    have l : turn (frame b U x) (last b U X i x)=turn (frame b U x*line U x i m) (X (x+m • unitStep i,i)) := by unfold last; rw [← turn_mul]
    rw [l,← Finset.add_sum_erase _ _ mb,add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => inner_nonneg X _ b i))
    rw [turn_norm]
    obtain ⟨km,kb⟩ := Finset.mem_erase.mp hk
    have kb := Finset.mem_range.mp kb
    have q : ∀ k : ℕ, offset b (x+k • unitStep i) i=(offset b x i+k)%b := by
      intro k
      induction k with
      | zero => rw [zero_smul,add_zero,add_zero,Nat.mod_eq_of_lt (offset_lt hb hN x i)]
      | succ k ih => rw [succ_nsmul,← add_assoc,offset_step hb hN,ih,Nat.mod_add_mod,add_assoc]
    have : offset b (x+k • unitStep i) i+1<b := by
      rw [q]
      rcases lt_or_ge (offset b x i+k) b with c | c
      · rw [Nat.mod_eq_of_lt c]; omega
      · rw [Nat.mod_eq_sub_mod c,Nat.mod_eq_of_lt (by omega)]; omega
    unfold inner; rw [if_pos this]
  have e : cellMean b (fun e => turnHom (U e)) (last b U X i) y=average b U X y i-((b:ℝ)^4)⁻¹ • ∑ d : Fin 4 → Fin b,
      (∑ k ∈ Finset.range b, turn (frame b U (y+cellPoint d)*line U (y+cellPoint d) i k) (X (y+cellPoint d+k • unitStep i,i))-
      turn (frame b U (y+cellPoint d)) (last b U X i (y+cellPoint d))) := by
    unfold cellMean average
    rw [if_pos h,if_pos h,Finset.sum_sub_distrib,smul_sub,sub_sub_cancel]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by rw [frame_map]; rfl
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have s := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun d _ => key d)
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
  refine mul_le_of_le_one_left (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun k _ => inner_nonneg X _ b i) ?_
  exact inv_le_one_of_one_le₀ (one_le_pow₀ b0)
end
end
end Paper
