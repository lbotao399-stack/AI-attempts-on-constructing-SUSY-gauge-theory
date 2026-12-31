import TargetReconstruction.Periodic.EnergyForm

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
variable {n m : ℕ}

/-- Bounded matrix elements of translations. -/
def Bound (o : Ops V) (G : Points V) : Prop :=
  ∀ w w' : Word V, Past w → Past w' → ∀ u, Reflected o w u → ∃ C : ℝ, ∀ t ≥ 0, ‖value G (u ++ back t w')‖ ≤ C

/-- Translating into the past contracts the reflection norm. -/
theorem contract (h : ValueLaws o G) (H : Bound o G) {t : ℝ} (ht : 0 ≤ t)
    (c : Fin n → ℂ) (F : Fin n → Pos V) :
    (IP G o c c (translate t ht ∘ F) (translate t ht ∘ F)).re ≤ (IP G o c c F F).re := by
  let P : Pos V → Pos V := translate (t+t) (add_nonneg ht ht)
  refine le_trans (iterate h _ P ?_ zero_le_one ?_ c F) (one_mul _).le
  · intro i j
    change value G (rf o (back t i.val) ++ back t j.val) = value G (rf o i.val ++ back (t+t) j.val)
    rw [← val_back h (join_ordered (back_past ht i.2) (back_past ht j.2)) t,
      back_append, rf_back, back_back, add_neg_cancel, back_zero, back_back]
  · intro i j
    obtain ⟨C,hC⟩ := H i.1 j.1 i.2 j.2 _ (reflected_rf _ _)
    refine ⟨C, fun k => ?_⟩
    have eq : (P^[k] j).1 = back (k * (t+t)) j.1 := by
      induction k with
      | zero => rw [Nat.cast_zero, zero_mul, back_zero]; rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change back (t+t) (P^[k] j).1 = _
        rw [ih, back_back]; congr 1; push_cast; ring
    unfold ip
    beta_reduce
    rw [eq, one_pow, mul_one]
    exact hC _ (by positivity)

variable {e : ℝ} {g : Test}

/-- A test supported in the time interval around zero needed for one insertion. -/
structure Small (e : ℝ) (g : Test) : Prop where
  pos : 0 < e
  compact : HasCompactSupport g
  time : ∀ x ∈ tsupport g, |x 3| ≤ e / 4

theorem Small.refl (hg : Small e g) : Small e (mirrorT 3 g) := by
  refine ⟨hg.pos, compact_refl hg.compact, fun x hx => ?_⟩
  have := hg.time _ (refl_supp hx)
  rwa [mirror_apply, if_pos rfl, abs_neg] at this

omit [AddCommGroup V] [Module ℂ V] in
theorem insert_past (v : V) (hg : Small e g) (w : Pos V) :
    Past ((v,move e g) :: back (2*e) w.1) := by
  have he := hg.pos
  have hl := back_past (show 0 ≤ 2*e by positivity) w.2
  have time : ∀ x ∈ tsupport (move e g), -(5/4)*e ≤ x 3 ∧ x 3 ≤ -(3/4)*e := fun x hx => by
    have := abs_le.mp (hg.time _ (move_supp hx))
    rw [PiLp.sub_apply, axis] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, hl.1.2⟩⟩, fun p hp x hx => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact compact_move hg.compact _
    · exact hl.1.1 p hp
  · obtain ⟨r, hr, z, hz, eq⟩ := back_supp hq hy
    linarith [(time x hx).1, w.2.2 r hr z hz]
  · rcases List.mem_cons.1 hp with rfl | hp
    · linarith [(time x hx).2]
    · exact hl.2 p hp x hx

/-- Insert a field at time `-e` and translate the remaining word by `2e` into the past. -/
def op (v : V) (hg : Small e g) (w : Pos V) : Pos V := ⟨_, insert_past v hg w⟩

def pair (o : Ops V) (v : V) (hg : Small e g) := op (o.star v) hg.refl ∘ op v hg

theorem ip_op (h : ValueLaws o G) (v : V) (hg : Small e g) (i j : Pos V) :
    ip G o (op v hg i) (op v hg j) = ip G o i (pair o v hg j) := by
  unfold ip
  rw [← val_back h (join_ordered (op v hg i).2 (op v hg j).2) (2*e)]
  change value G (back (2*e) (rf o ((v,move e g) :: back (2*e) i.val) ++
    (v,move e g) :: back (2*e) j.val)) = _
  rw [rf_cons, rf_back, List.append_assoc, List.singleton_append, back_append,
    back_back, add_neg_cancel, back_zero, back_cons, mirror_move, move_move, show 2*e + -e = e by ring]
  rfl

theorem link_add (o : Ops V) (v : V) (e : ℝ) (g : Test) (j : ℕ) :
    link o e v g (2+j) = ((link o e v g j).1, move (4*e) (link o e v g j).2) := by
  have par : Even (2+j) ↔ Even j := by rw [Nat.even_add]; simp
  have time : (2 * ((2+j : ℕ) : ℝ) + 1) * e = 4*e + (2*j + 1)*e := by push_cast; ring
  unfold link
  simp only [time, par]
  by_cases hj : Even j <;> simp only [hj, ↓reduceIte] <;>
    exact Prod.ext rfl (move_move (4*e) ((2*j+1)*e) _).symm

theorem chain_add (o : Ops V) (v : V) (e : ℝ) (g : Test) (k : ℕ) :
    chain o e v g (2+k) = (o.star v, move e (mirrorT 3 g)) :: (v, move (3*e) g) ::
      back (4*e) (chain o e v g k) := by
  have two : chain o e v g 2 = [(o.star v, move e (mirrorT 3 g)), (v, move (3*e) g)] := by
    unfold chain
    rw [show List.range 2 = [0,1] by rfl]
    norm_num [link, move, show (2:ℝ) + 1 = 3 by norm_num]
  have eq : chain o e v g (2+k) = chain o e v g 2 ++ back (4*e) (chain o e v g k) := by
    unfold chain back
    rw [List.range_add, List.map_append, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun j _ => link_add o v e g j)
  rw [eq, two]; rfl

/-- Each iteration contributes two successive links to the chain. -/
theorem pair_pow (o : Ops V) (v : V) (hg : Small e g) (j : Pos V) (k : ℕ) :
    ((pair o v hg)^[k] j).1 = chain o e v g (2*k) ++ back (2 * ((2*k : ℕ) : ℝ) * e) j.1 := by
  induction k with
  | zero => simp [chain, back_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (o.star v, move e (mirrorT 3 g)) :: back (2*e) ((v,move e g) ::
      back (2*e) ((pair o v hg)^[k] j).1) = _
    rw [back_cons, move_move, back_back, show 2*e + e = 3*e by ring,
      show 2*e + 2*e = 4*e by ring, ih, back_append, back_back,
      show 2*(k+1) = 2 + 2*k by omega, chain_add]
    rw [show 4*e + 2 * ((2*k : ℕ) : ℝ) * e = 2 * ((2+2*k : ℕ) : ℝ) * e by push_cast; ring]
    rfl

/-- The exponential rate in the chain estimate bounds the norm of one insertion. -/
theorem op_le (h : ValueLaws o G) (v : V) (hg : Small e g) {X : ℝ}
    (H : ∀ u u' : Word V, Decreasing (u ++ u') → (∀ p ∈ u, ∀ x ∈ tsupport p.2, 0 < x 3) →
      (∀ p ∈ u', ∀ x ∈ tsupport p.2, x 3 < 0) →
      Grows X fun k => value G (u ++ chain o e v g k ++ back (2 * k * e) u'))
    (c : Fin n → ℂ) (F : Fin n → Pos V) :
    (IP G o c c (op v hg ∘ F) (op v hg ∘ F)).re ≤ X^2 * (IP G o c c F F).re := by
  refine iterate h _ _ (ip_op h v hg) (sq_nonneg X) (fun i j => ?_) c F
  obtain ⟨B,hB⟩ := H _ _ (join_ordered (o := o) i.2 j.2) (rf_future i.2) j.2.2
  refine ⟨B, fun k => ?_⟩
  unfold ip
  beta_reduce
  rw [pair_pow, ← List.append_assoc, ← pow_mul]
  exact hB (2*k)

end Energy
end
end TargetReconstruction.Periodic
