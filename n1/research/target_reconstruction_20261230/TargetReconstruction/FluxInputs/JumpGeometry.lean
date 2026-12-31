import TargetReconstruction.FluxInputs.JumpStats
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

abbrev X := Fin 3 → ℝ
abbrev Z := Fin 4 → ℂ
abbrev P (k : ℕ) := Fin k → Z
abbrev Q (k : ℕ) := P k × ℂ

def ev (ξ : X) (w : ℂ) := event ξ (-I * w)

/-- The event has the prescribed spatial coordinates. -/
@[simp] theorem ev_space (ξ : X) (w : ℂ) (a : Fin 3) :
    ev ξ w a.castSucc = (ξ a : ℂ) := by simp [ev, event]

/-- The event has the Wick rotated time coordinate. -/
@[simp] theorem ev_time (ξ : X) (w : ℂ) : ev ξ w 3 = -I * w := by
  exact Fin.snoc_last (n:=3) (α := fun _ => ℂ) (-I * w) (fun a => (ξ a : ℂ))

/-- The event depends continuously on its coordinates. -/
@[fun_prop] theorem ev_cont : Continuous (fun z : X × ℂ => ev z.1 z.2) := by
  apply continuous_pi
  intro μ
  induction μ using Fin.lastCases with
  | last => simp only [show Fin.last 3 = 3 from rfl, ev_time]; fun_prop
  | cast a => simp only [ev_space]; fun_prop

/-- The event depends holomorphically on Euclidean time. -/
@[fun_prop] theorem ev_diff (ξ : X) : Differentiable ℂ (ev ξ) := by
  apply differentiable_pi.mpr
  intro μ
  induction μ using Fin.lastCases with
  | last => simp only [show Fin.last 3 = 3 from rfl, ev_time]; fun_prop
  | cast a => simp only [ev_space]; fun_prop

def before (x y : Z) := (fun μ => (x μ - y μ).im) ∈ Wick.cone

def Room (i : Fin k) (q : Q k) : Prop :=
  q.1 ∈ tube k ∧ (∀ n, n < i → before (q.1 n) (ev 0 q.2)) ∧
    ∀ n, i < n → before (ev 0 q.2) (q.1 n)

def Flat (i : Fin k) (q : Q k) : Prop := ∀ a : Fin 3, (q.1 i a.castSucc).im = 0

def gap (i : Fin k) (q : Q k) := q.2.re + (q.1 i 3).im

variable {i : Fin k} {q : Q k}

/-- The inequalities involving all other fields are open. -/
theorem room_open (i : Fin k) : IsOpen {q | Room i q} := by
  have c : Continuous fun q : Q k => ev 0 q.2 :=
    ev_cont.comp (continuous_const.prodMk continuous_snd)
  simp only [Room, setOf_and, setOf_forall]
  refine (Wick.isOpen_tube.preimage continuous_fst).inter (IsOpen.inter ?_ ?_)
  all_goals
    refine isOpen_iInter_of_finite fun n => isOpen_iInter_of_finite fun _ =>
      Wick.isOpen_cone.preimage ?_
    exact continuous_pi fun μ => Complex.continuous_im.comp
      (Continuous.sub (by first | exact (continuous_apply μ).comp c | fun_prop)
        (by first | exact (continuous_apply μ).comp c | fun_prop))

/-- An insertion preserves the tube when its pairwise inequalities hold. -/
theorem insert_tube {p : P k} (hp : p ∈ tube k) {j : Fin (k+1)} {x : Z}
    (hl : ∀ n : Fin k, n.val < j.val → before (p n) x)
    (hr : ∀ n : Fin k, j.val ≤ n.val → before x (p n)) : ins j x p ∈ tube (k+1) := by
  apply Wick.mem_tube.mpr
  intro a b h
  change before (ins j x p a) (ins j x p b)
  rcases Fin.eq_self_or_eq_succAbove j a with ha|⟨m,ha⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove j b with hb|⟨n,hb⟩ <;> subst a b
  · exact (lt_irrefl _ h).elim
  · simpa [ins] using hr n ((Fin.lt_succAbove_iff_le_castSucc _ _).mp h)
  · simpa [ins] using hl m ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp h)
  · simp only [ins, Fin.insertNth_apply_succAbove]
    exact hp m n (Fin.succAbove_lt_succAbove_iff.mp h)

/-- Spatial coordinates do not affect the imaginary differences. -/
theorem ev_im (ξ : X) (w : ℂ) (μ : Fin 4) : (ev ξ w μ).im = (ev 0 w μ).im := by
  induction μ using Fin.lastCases with
  | last => simp [show Fin.last 3 = 3 from rfl]
  | cast => simp

/-- The sign of the gap determines the available order. -/
theorem orders (hr : Room i q) (hf : Flat i q) (ξ : X) :
    (0 < gap i q → ins i.castSucc (ev ξ q.2) q.1 ∈ tube (k+1)) ∧
    (gap i q < 0 → ins i.succ (ev ξ q.2) q.1 ∈ tube (k+1)) := by
  have l (n) (hn : n < i) : before (q.1 n) (ev ξ q.2) := by
    unfold before; simp only [sub_im, ev_im ξ]; simpa only [before, sub_im] using hr.2.1 n hn
  have r (n) (hn : i < n) : before (ev ξ q.2) (q.1 n) := by
    unfold before; simp only [sub_im, ev_im ξ]; simpa only [before, sub_im] using hr.2.2 n hn
  have z (a : Fin 3) := hf a
  constructor
  · intro h
    refine insert_tube hr.1 l fun n hn => ?_
    rcases (show i ≤ n from hn).eq_or_lt with e|e
    · subst n
      unfold gap at h
      unfold before Wick.cone
      simp only [mem_setOf_eq]
      rw [Wick.form_eq]
      have b : (ev ξ q.2 3 - q.1 i 3).im < 0 := by simp; linarith
      refine ⟨b, ?_⟩
      have a (n : Fin 3) : (ev ξ q.2 n.castSucc - q.1 i n.castSucc).im = 0 := by simp [z]
      simpa only [show (0:Fin 4) = (0:Fin 3).castSucc from rfl,
        show (1:Fin 4) = (1:Fin 3).castSucc from rfl, show (2:Fin 4) = (2:Fin 3).castSucc from rfl,
        a, zero_pow (by decide : 2 ≠ 0), sub_zero] using
        (show 0 < (ev ξ q.2 3 - q.1 i 3).im ^ 2 from sq_pos_iff.mpr b.ne)
    · exact r n e
  · intro h
    refine insert_tube hr.1 (fun n hn => ?_) (fun n hn => r n hn)
    rcases (show n ≤ i from Nat.le_of_lt_succ hn).eq_or_lt with e|e
    · subst n
      unfold gap at h
      unfold before Wick.cone
      simp only [mem_setOf_eq]
      rw [Wick.form_eq]
      have b : (q.1 i 3 - ev ξ q.2 3).im < 0 := by simp; linarith
      refine ⟨b, ?_⟩
      have a (n : Fin 3) : (q.1 i n.castSucc - ev ξ q.2 n.castSucc).im = 0 := by simp [z]
      simpa only [show (0:Fin 4) = (0:Fin 3).castSucc from rfl,
        show (1:Fin 4) = (1:Fin 3).castSucc from rfl, show (2:Fin 4) = (2:Fin 3).castSucc from rfl,
        a, zero_pow (by decide : 2 ≠ 0), sub_zero] using
        (show 0 < (q.1 i 3 - ev ξ q.2 3).im ^ 2 from sq_pos_iff.mpr b.ne)
    · exact l n e


end TargetReconstruction.Flux.Jump
end
