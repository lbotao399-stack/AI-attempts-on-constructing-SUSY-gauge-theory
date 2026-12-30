import Std

/-!
Ordered contraction at a cut alias and finite changes of the input graph.
All maps act on vectors. The hypotheses retain the order of unlike maps.
No analytic continuation, adjoint construction, or gap bound is implicit.
-/
namespace Alias

class Space (V : Type) extends Zero V, Add V, Sub V where
  comm (a b : V) : a + b = b + a
  assoc (a b c : V) : (a + b) + c = a + (b + c)
  addzero (a : V) : a + 0 = a
  cancel (a b : V) : (a + b) - b = a
  restore (a b : V) : (a - b) + b = a

variable {A B F G O : Type} [Space A] [Space B] [Space F] [Space G] [Space O]

theorem sub_iff (a b c : A) : a - b = c ↔ a = c + b := by
  constructor
  · intro h
    rw [← h, Space.restore]
  · intro h
    rw [h, Space.cancel]

theorem plus_sub (a b c : A) : a + (b - c) = (a + b) - c := by
  symm
  rw [sub_iff, Space.assoc, Space.restore]

theorem sub_plus (a b c : A) : a - b + c = a + c - b := by
  rw [Space.comm (a - b), plus_sub, Space.comm c]

theorem sub_sub (a b c : A) : a - (b - c) = a + c - b := by
  apply (sub_iff ..).2
  have k : a + c = (a + c - b) + (b - c) + c := by
    rw [Space.assoc, Space.restore, Space.restore]
  exact (Space.cancel a c).symm.trans
    ((congrArg (fun x => x - c) k).trans (Space.cancel _ c))

theorem swap_sub (a b c : A) : a - b - c = a - c - b := by
  rw [sub_iff, sub_iff, Space.assoc, Space.comm c b, ← Space.assoc,
    Space.restore, Space.restore]

structure Lin (V W : Type) [Space V] [Space W] where
  run : V → W
  add : ∀ a b, run (a + b) = run a + run b
  zero : run 0 = 0

instance : CoeFun (Lin A B) (fun _ => A → B) := ⟨Lin.run⟩

theorem map_sub (T : Lin A B) (a b : A) : T (a - b) = T a - T b := by
  symm
  rw [sub_iff, ← T.add, Space.restore]

/-- The nonprincipal terms can already include their separate weights. -/
def tail : List (Lin A B) → Lin A B
  | [] => ⟨fun _ => 0, fun _ _ => (Space.addzero _).symm, rfl⟩
  | T :: ts =>
    ⟨fun a => T a + tail ts a, by
      intro a b
      dsimp
      rw [T.add, (tail ts).add, Space.assoc, Space.assoc, ← Space.assoc (T b),
        Space.comm (T b), Space.assoc]
    , by dsimp; rw [T.zero, (tail ts).zero, Space.addzero]⟩

theorem tail_cons (T : Lin A B) (ts : List (Lin A B)) (a : A) :
    tail (T :: ts) a = T a + tail ts a := by
  rw [tail]

/-- X is the coarse graph X'. The application takes J = X'† and
D = (1 + X'J)⁻¹. Only the indicated right inverse is needed here. -/
structure Band (A B : Type) [Space A] [Space B] where
  X : Lin A B
  J : Lin B A
  D : Lin B B
  rightInv : ∀ b, D b + X (J (D b)) = b

def Y (r : Band A B) : Lin B A :=
  ⟨fun b => r.J (r.D b), by intro a b; dsimp; rw [r.D.add, r.J.add],
   by dsimp; rw [r.D.zero, r.J.zero]⟩

theorem diag (r : Band A B) (b : B) : b - r.X (Y r b) = r.D b := by
  exact (sub_iff ..).2 (r.rightInv b).symm

theorem graph_pole (r : Band A B) (a : A) :
    r.X a - r.X (Y r (r.X a)) = r.D (r.X a) :=
  diag r _

/-- Remove the principal term from the coarse alias sum. -/
def part (r : Band A B) (U : Lin A B) (a : A) := r.X a - U a

theorem cut_left (r : Band A B) (U : Lin A B) (b : B) :
    part r U (Y r b) = b - r.D b - U (Y r b) := by
  have h : b - r.D b = r.X (Y r b) := by
    rw [sub_iff, Space.comm]
    exact (r.rightInv b).symm
  rw [h, part]

theorem cut_right (r : Band A B) (U : Lin A B) (a : A) :
    Y r (part r U a) = Y r (r.X a) - Y r (U a) :=
  map_sub _ _ _

/-- In the source H₋₊ = DX, H₋₋ = XY, and 1-H₊₊ = YX.
No interchange of a plus and minus factor is used. -/
theorem pole_cancel (r : Band A B) (U : Lin A B) (a : A) :
    part r U a - part r U (Y r (part r U a)) =
      r.D (r.X a) - U a + r.X (Y r (U a)) +
        U (Y r (r.X a)) - U (Y r (U a)) := by
  simp only [part, map_sub]
  rw [sub_sub, sub_sub, ← graph_pole, ← plus_sub, ← plus_sub]
  rw [Space.assoc, Space.comm (U _ - U _), ← Space.assoc, plus_sub (r.X a - U a),
    ← sub_plus (r.X a - U a), swap_sub]

/-- s and t act by t₀² on the minus and plus spaces respectively. -/
def principal (r : Band A B) (X0 : Lin A B) (t : Lin A A) (a : A) :=
  X0 a - X0 (t (Y r (X0 a)))

theorem principal_cut (r : Band A B) (X0 U : Lin A B)
    (s : Lin B B) (t : Lin A A)
    (hs : ∀ a, s (X0 a) + U a = r.X a)
    (ht : ∀ b, t (Y r b) = Y r (s b)) (a : A) :
    s (principal r X0 t a) = part r U a - part r U (Y r (part r U a)) := by
  have h (x : A) : s (X0 x) = part r U x := ((sub_iff ..).2 (hs x).symm).symm
  rw [principal, map_sub, ht, h, h]

theorem principal_sum (r : Band A B) (X0 : Lin A B) (ts : List (Lin A B))
    (s : Lin B B) (t : Lin A A)
    (hs : ∀ a, s (X0 a) + tail ts a = r.X a)
    (ht : ∀ b, t (Y r b) = Y r (s b)) (a : A) :
    s (principal r X0 t a) =
      r.D (r.X a) - tail ts a + r.X (Y r (tail ts a)) +
        tail ts (Y r (r.X a)) - tail ts (Y r (tail ts a)) :=
  (principal_cut r X0 (tail ts) s t hs ht a).trans (pole_cancel r (tail ts) a)

/-!
The update keeps the two rectangular columns fixed. M = K A_F is the
undressed contraction. For a target A_F x the new retained solution is
u in the old fine range and w in the coarse complement. The dressed
output is u + C u. The second changed graph below is called E.
-/

def compose (T : Lin B F) (S : Lin A B) : Lin A F :=
  ⟨fun a => T (S a), by intro a b; dsimp; rw [S.add, T.add],
   by dsimp; rw [S.zero, T.zero]⟩

theorem retained_equation (af : Lin F O) (ag : Lin G O) (K : Lin O F)
    (C : Lin F F) (x u : F) (w : G) (hu : K (af u) = u)
    (hw : K (ag w) = 0) (target : af (u + C u) + ag w = af x) :
    u + compose K af (C u) = compose K af x := by
  have h := congrArg K.run target
  rw [af.add, K.add, K.add, hu, hw, Space.addzero] at h
  exact h

/-- Solve I + M C on the fine space. Only the stated side of the
inverse is used in each lemma. -/
def changed (M C S : Lin F F) : Lin F F :=
  ⟨fun x => S (M x) + C (S (M x)), by
    intro a b
    dsimp
    rw [M.add, S.add, C.add, Space.assoc, Space.assoc, ← Space.assoc (S (M b)),
      Space.comm (S (M b)), Space.assoc]
  , by dsimp; rw [M.zero, S.zero, C.zero, Space.addzero]⟩

theorem graph_resum (af : Lin F O) (ag : Lin G O) (K : Lin O F)
    (C S : Lin F F) (x u : F) (w : G) (hu : K (af u) = u)
    (hw : K (ag w) = 0) (target : af (u + C u) + ag w = af x)
    (hs : ∀ a, S (a + compose K af (C a)) = a) :
    u + C u = changed (compose K af) C S x := by
  have h := congrArg S.run (retained_equation af ag K C x u w hu hw target)
  rw [hs] at h
  exact congrArg (fun a => a + C a) h

theorem graph_update (M C S : Lin F F) (hs : ∀ a, S a + M (C (S a)) = a)
    (x : F) : changed M C S x - M x =
      C (S (M x)) - M (C (S (M x))) := by
  change S (M x) + C (S (M x)) - M x = _
  apply (sub_iff ..).2
  conv => rhs; rhs; rw [← hs (M x)]
  rw [Space.comm (S (M x)) (M _), ← Space.assoc, Space.restore, Space.comm]

theorem old_range (M C S : Lin F F) (hp : ∀ a, M (M a) = M a)
    (hs : ∀ a, S a + M (C (S a)) = a) (x : F) :
    M (S (M x)) = S (M x) := by
  have h := congrArg M.run (hs (M x))
  rw [M.add, hp, hp] at h
  have e := h.trans (hs (M x)).symm
  have t := congrArg (fun a => a - M (C (S (M x)))) e
  dsimp only at t
  rw [Space.cancel, Space.cancel] at t
  exact t

theorem update_fixes (M C S : Lin F F) (hs : ∀ a, S (a + M (C a)) = a)
    (u : F) (hu : M u = u) :
    changed M C S (u + C u) = u + C u := by
  change S (M (u + C u)) + C (S (M (u + C u))) = _
  rw [M.add, hu, hs]

theorem update_projection (M C S : Lin F F) (hp : ∀ a, M (M a) = M a)
    (hl : ∀ a, S (a + M (C a)) = a) (hr : ∀ a, S a + M (C (S a)) = a) (x : F) :
    changed M C S (changed M C S x) = changed M C S x :=
  update_fixes M C S hl _ (old_range M C S hp hr x)

/-- The ordered difference is (I - M_E)(E - C)(I + M C)⁻¹ M. -/
theorem graph_secant (M C E S T : Lin F F) (hp : ∀ a, M (M a) = M a)
    (hs : ∀ a, S a + M (C (S a)) = a) (ht : ∀ a, T (a + M (E a)) = a)
    (x : F) :
    changed M E T x - changed M C S x =
      (E (S (M x)) - C (S (M x))) -
      changed M E T (E (S (M x)) - C (S (M x))) := by
  let u := S (M x)
  have hu : M u = u := old_range M C S hp hs x
  have h := update_fixes M E T ht u hu
  have hj : M (u + C u) = M x := by
    rw [M.add, hu]
    exact hs (M x)
  have hf : changed M E T (u + C u) = changed M E T x := by
    change T (M (u + C u)) + E (T (M (u + C u))) = _
    rw [hj]
    rfl
  have he : u + E u = (E u - C u) + (u + C u) := by
    rw [Space.comm u (C u), ← Space.assoc, Space.restore, Space.comm]
  rw [he, Lin.add, hf] at h
  change changed M E T x - (u + C u) = E u - C u - changed M E T (E u - C u)
  rw [sub_iff, sub_plus]
  symm
  rw [sub_iff, Space.comm (changed _ _ _ x)]
  exact h.symm

end Alias
