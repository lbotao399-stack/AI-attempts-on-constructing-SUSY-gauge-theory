import TargetReconstruction.Cone.Gns

/-! The heat representation for smooth words with separated time supports. -/

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Heat

variable {V : Type}

def TestBump (f : Space → ℂ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

def Ordered (w : FWord V) : Prop :=
  (∀ e ∈ w, TestBump e.2) ∧ w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, y 3 < x 3

def Before (w : FWord V) : Prop :=
  Ordered w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 < 0

def test (f : Space → ℂ) : Test := by
  classical
  exact if h : TestBump f then h.2.toSchwartzMap h.1 else 0

lemma test_eq {f} (h : TestBump f) : ⇑(test f) = f := by
  unfold test
  rw [dif_pos h]
  rfl

def pack (w : FWord V) : Word V := w.map fun e => (e.1, test e.2)

lemma decreasing {w : FWord V} (h : Ordered w) : Decreasing (pack w) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    change HasCompactSupport ⇑(test p.2)
    rw [test_eq (h.1 p hp)]
    exact (h.1 p hp).2
  · rw [pack, List.pairwise_map]
    refine h.2.imp_of_mem fun {a b} ha hb hab => ?_
    simp only [test_eq (h.1 a ha), test_eq (h.1 b hb)]
    exact hab

lemma past {w : FWord V} (h : Before w) : TargetReconstruction.Past (pack w) := by
  refine ⟨decreasing h.1, ?_⟩
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  simp only [test_eq (h.1.1 p hp)]
  exact h.2 p hp

lemma flip_time (x : Space) : flip x 3 = -x 3 := by simp [flip]; ring
lemma flip_inv (x : Space) : flip (flip x) = x := by
  change flip x - (2 * flip x 3) • axis 3 = x
  rw [flip_time, flip]
  module

def mirror : Space ≃ₜ Space where
  toFun := flip
  invFun := flip
  left_inv := flip_inv
  right_inv := flip_inv
  continuous_toFun := by unfold flip; fun_prop
  continuous_invFun := by unfold flip; fun_prop

lemma mirror_bump {f : Space → ℂ} (h : TestBump f) : TestBump (fun x => conj (f (flip x))) :=
  ⟨conjCLE.contDiff.comp (h.1.comp (show ContDiff ℝ ∞ flip by unfold flip; fun_prop)),
    (h.2.comp_homeomorph mirror).comp_left (g := (starRingEnd ℂ : ℂ → ℂ)) (map_zero _)⟩

lemma mirror_mem {f : Space → ℂ} {x} (hx : x ∈ tsupport fun y => conj (f (flip y))) :
    flip x ∈ tsupport f := by
  refine closure_minimal (s := Function.support fun y => conj (f (flip y))) ?_
    ((isClosed_tsupport f).preimage mirror.continuous) hx
  exact fun y hy => subset_tsupport f (fun h => hy ((congrArg (starRingEnd ℂ) h).trans (map_zero _)))

lemma move_bump {f : Space → ℂ} (h : TestBump f) (a : Space) : TestBump (fun x => f (x-a)) :=
  ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph (Homeomorph.subRight a)⟩

lemma move_mem {f : Space → ℂ} {x a : Space} (hx : x ∈ tsupport fun y => f (y-a)) :
    x-a ∈ tsupport f := by
  exact closure_minimal (s := Function.support fun y => f (y-a)) (fun y hy => @subset_tsupport _ _ _ _ f (y-a) hy)
    ((isClosed_tsupport f).preimage (Homeomorph.subRight a).continuous) hx

lemma move_order {w : FWord V} (h : Ordered w) (a : Space) : Ordered (fmove a w) := by
  refine ⟨?_, List.pairwise_map.mpr (h.2.imp fun {p q} hp x hx y hy => ?_)⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact move_bump (h.1 p hp) a
  · have := hp _ (move_mem hx) _ (move_mem hy)
    simpa using this

def back (t : ℝ) := -(t • axis 3)

lemma back_time (t : ℝ) : back t 3 = -t := by simp [back,axis]

lemma move_before {w : FWord V} (h : Before w) {t : ℝ} (ht : 0 ≤ t) :
    Before (fmove (back t) w) := by
  refine ⟨move_order h.1 _, ?_⟩
  intro e he x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have := h.2 p hp _ (move_mem hx)
  rw [PiLp.sub_apply, back_time] at this
  linarith

lemma earlier {w : FWord V} (h : Ordered w) (t : ℝ) :
    Earlier t (pack w) (pack (fmove (back t) w)) := by
  simp only [Earlier, pack, fmove, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same, Function.comp_def]
  intro e he
  refine ⟨trivial, fun x => ?_⟩
  rw [test_eq (move_bump (h.1 e he) _), test_eq (h.1 e he)]
  simp [back, axis]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

lemma mirror_order (o : Ops V) {w : FWord V} (h : Ordered w) : Ordered (fmirror o w) := by
  constructor
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    exact mirror_bump (h.1 p hp)
  · rw [fmirror, List.pairwise_reverse, List.pairwise_map]
    refine h.2.imp fun {p q} hp x hx y hy => ?_
    have := hp _ (mirror_mem hy) _ (mirror_mem hx)
    simpa only [flip_time, neg_lt_neg_iff] using this

lemma both (o : Ops V) {a b : FWord V} (ha : Before a) (hb : Before b) :
    Ordered (fmirror o a ++ b) := by
  have h := mirror_order o ha.1
  refine ⟨fun e he => (List.mem_append.mp he).elim (h.1 e) (hb.1.1 e),
    List.pairwise_append.mpr ⟨h.2, hb.1.2, ?_⟩⟩
  intro e he f hf x hx y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
  have := ha.2 p hp _ (mirror_mem hx)
  rw [flip_time] at this
  linarith [hb.2 f hf y hy]

lemma reflected (o : Ops V) {w : FWord V} (h : Ordered w) :
    Reflected o (pack w) (pack (fmirror o w)) := by
  simp only [Reflected, pack, fmirror, List.map_reverse, List.reverse_reverse, List.map_map,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, Function.comp_def]
  intro e he
  refine ⟨trivial, fun x => ?_⟩
  simp only [test_eq (mirror_bump (h.1 e he)), test_eq (h.1 e he), flip_inv]

lemma fcorr_len (G : Points V) (w : FWord V) {n : ℕ} (e : n = w.length) :
    fcorr G w = ∫ x : Fin n → Space, (∏ i, (w.get (i.cast e)).2 (x i)) *
      G n x fun i => (w.get (i.cast e)).1 := by subst e; rfl

lemma pack_value (G : Points V) {w : FWord V} (h : Ordered w) : value G (pack w) = fcorr G w := by
  rw [fcorr_len G w (show (pack w).length = w.length by simp [pack]), value]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have key (i : Fin (pack w).length) : (pack w).get i =
      ((w.get (i.cast (by simp [pack]))).1, test (w.get (i.cast (by simp [pack]))).2) := by simp [pack]
  simp only [key, fun i => test_eq (h.1 _ (w.get_mem i))]

omit [AddCommGroup V] [Module ℂ V] in
lemma injective_of_prod {w : FWord V} (h : Ordered w) {x : Fin w.length → Space}
    (nz : ∏ i, (w.get i).2 (x i) ≠ 0) : Function.Injective x := by
  have mem (i) : x i ∈ tsupport (w.get i).2 :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ i))
  intro i j e
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · have := List.pairwise_iff_get.mp h.2 i j l _ (mem i) _ (mem j)
    rw [e] at this
    exact lt_irrefl _ this
  · have := List.pairwise_iff_get.mp h.2 j i l _ (mem j) _ (mem i)
    rw [e] at this
    exact lt_irrefl _ this

lemma translate (r : RightAngles o G) {w : FWord V} (h : Ordered w) (a : Space) :
    fcorr G (fmove a w) = fcorr G w := by
  rw [fcorr_len _ _ (show w.length = (fmove a w).length by simp [fmove]),
    ← integral_add_right_eq_self _ (fun _ : Fin w.length => a), fcorr]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fmove, List.get_eq_getElem, Fin.val_cast, List.getElem_map, Pi.add_apply, add_sub_cancel_right]
  by_cases nz : ∏ i, (w.get i).2 (x i) = 0
  · simp only [List.get_eq_getElem] at nz
    rw [nz, zero_mul, zero_mul]
  exact congrArg (_ * ·) (r.translation _ a x _ (injective_of_prod h nz))

lemma point_congr {k : ℕ} {x : Fin k → Space} (hx : Function.Injective x) (u v : Fin k → V)
    (h : ∀ j, IsNull G (u j - v j)) : G k x u = G k x v := by
  classical
  suffices ∀ s : Finset (Fin k), G k x (s.piecewise u v) = G k x v by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
    nth_rw 2 [← Function.update_eq_self j (s.piecewise u v)]
    rw [← (G k x).map_update_sub, Finset.piecewise_eq_of_notMem _ _ _ hj]
    exact h j k j _ x hx

def Same (G : Points V) (e e' : V × (Space → ℂ)) := e.2 = e'.2 ∧ IsNull G (e.1 - e'.1)

lemma same (G : Points V) (w : FWord V) : List.Forall₂ (Same G) w w := by
  refine List.forall₂_same.mpr fun p _ => ⟨rfl, ?_⟩
  rw [sub_self]
  intro k i u x _
  exact (G k x).map_coord_zero i (Function.update_self _ _ _)

lemma same_corr {w w' : FWord V} (h : Ordered w) (e : List.Forall₂ (Same G) w w') :
    fcorr G w = fcorr G w' := by
  have key (i : Fin w.length) : Same G (w.get i) (w'.get (i.cast e.length_eq)) :=
    (List.forall₂_iff_get.mp e).2 i.val i.isLt (by rw [← e.length_eq]; exact i.isLt)
  rw [fcorr_len G w' e.length_eq, fcorr]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fun i => (key i).1.symm]
  by_cases nz : ∏ i, (w.get i).2 (x i) = 0
  · rw [nz, zero_mul, zero_mul]
  exact congrArg (_ * ·) (point_congr (injective_of_prod h nz) _ _ fun i => (key i).2)

lemma double (r : RightAngles o G) (w : FWord V) :
    List.Forall₂ (Same G) (fmirror o (fmirror o w)) w := by
  simp only [fmirror, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    flip_inv, conj_conj, List.forall₂_map_left_iff, List.forall₂_same]
  exact fun p _ => ⟨rfl, r.star_star _⟩
omit [AddCommGroup V] [Module ℂ V] in
lemma move_move (a b : Space) (w : FWord V) : fmove a (fmove b w) = fmove (a+b) w := by
  simp [fmove, Function.comp_def, sub_sub]

omit [AddCommGroup V] [Module ℂ V] in
lemma move_zero (w : FWord V) : fmove 0 w = w := by simp [fmove]

lemma mirror_move (o : Ops V) (t : ℝ) (w : FWord V) :
    fmirror o (fmove (back t) w) = fmove (t • axis 3) (fmirror o w) := by
  have e (x : Space) : flip (x - t • axis 3) = flip x - back t := by
    simp only [flip, PiLp.sub_apply, PiLp.smul_apply, axis, PiLp.single_eq_same,
      smul_eq_mul, mul_one, back]
    module
  simp only [fmirror, fmove, List.map_reverse, List.map_map, Function.comp_def, e]

abbrev S (V : Type) := {w : FWord V // Before w}

def τ (t : ℝ) (w : S V) : S V :=
  if h : 0 ≤ t then ⟨_, move_before w.2 h⟩ else w

omit [AddCommGroup V] [Module ℂ V] in
lemma act {t : ℝ} (h : 0 ≤ t) (w : S V) : (τ t w).val = fmove (back t) w.val := by
  simp [τ, h]

def K (o : Ops V) (G : Points V) (a b : S V) := fcorr G (fmirror o a.val ++ b.val)

lemma toValue (o : Ops V) (G : Points V) (a b : S V) :
    K o G a b = value G (pack (fmirror o a.val) ++ pack b.val) := by
  rw [K, ← pack_value G (both o a.2 b.2), pack, List.map_append]
  rfl

lemma laws (r : RightAngles o G) : Gns.Laws (K o G) τ where
  pos n c w := by
    simp only [toValue]
    exact r.positive n c (fun i => pack (w i).val) _ (fun i => past (w i).2)
      (fun i => reflected o (w i).2.1)
  herm a b := by
    have h := both o b.2 a.2
    have e := r.real _ _ (decreasing h) (reflected o h)
    rw [pack_value G (mirror_order o h), pack_value G h] at e
    rw [K, K, ← e, show fmirror o (fmirror o b.val ++ a.val) =
        fmirror o a.val ++ fmirror o (fmirror o b.val) by simp [fmirror]]
    symm
    apply same_corr
    · simpa only [fmirror, List.map_append, List.reverse_append] using mirror_order o h
    · exact List.rel_append (same _ _) (double r _)
  zero w := by
    apply Subtype.ext
    rw [act le_rfl, show back 0 = 0 by simp [back], move_zero]
  add s hs t ht w := by
    apply Subtype.ext
    rw [act (add_nonneg hs ht), act hs, act ht, move_move]
    simp [back, add_smul, add_comm]
  sym t ht a b := by
    have e := translate r (both o a.2 (τ t b).2) (t • axis 3)
    rw [act ht, show fmove (t • axis 3) (fmirror o a.val ++ fmove (back t) b.val) =
        fmove (t • axis 3) (fmirror o a.val) ++ fmove (t • axis 3) (fmove (back t) b.val)
          by simp [fmove], move_move, show t • axis 3 + back t = 0 by simp [back], move_zero] at e
    rw [K, K, act ht, act ht, mirror_move]
    exact e
  bound w := by
    obtain ⟨C,hC⟩ := r.bounded _ _ (fun t => pack (fmove (back t) w.val))
      (past w.2) (reflected o w.2.1) (fun t _ => earlier w.2.1 t)
    refine ⟨C, fun t ht => ?_⟩
    rw [toValue, act ht]
    exact hC t ht

omit [AddCommGroup V] [Module ℂ V] in
lemma slim_order {w : FWord V} {r : ℝ} (h : Slim r w) : Ordered w :=
  ⟨fun p hp => ⟨(h.1 p hp).1, (h.1 p hp).2.1⟩, h.2⟩

lemma slim_mirror (o : Ops V) {w : FWord V} {r : ℝ} (h : Slim r w) : Slim r (fmirror o w) := by
  have b := mirror_order o (slim_order h)
  refine ⟨fun e he => ⟨(b.1 e he).1, (b.1 e he).2, ?_⟩, b.2⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
  simpa only [flip_time, abs_neg] using (h.1 p hp).2.2 _ (mirror_mem hx)

def atTime {t : ℝ} (ht : 0 < t) {w : FWord V} (h : Slim (t/4) w) : S V := by
  refine ⟨fmove (back (t/2)) w, move_order (slim_order h) _, ?_⟩
  intro e he x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have := (abs_lt.mp ((h.1 p hp).2.2 _ (move_mem hx))).2
  rw [PiLp.sub_apply, back_time] at this
  linarith

omit [AddCommGroup V] [Module ℂ V] in
lemma later {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) {w : FWord V} (h : Slim (t/4) w) :
    (τ ((T-t)/2) (atTime ht h)).val = fmove (back (T/2)) w := by
  rw [act (by linarith)]
  change fmove _ (fmove (back (t/2)) w) = _
  rw [move_move, show back ((T-t)/2) + back (t/2) = back (T/2) by unfold back; module]

end Heat

open Heat in
/-- N6. Apply the symmetric contraction semigroup to both sums of smeared words. -/
theorem heatNode : HeatNode := by
  intro V _ _ o G r ι _ U t ht hU
  obtain ⟨H,ng,ip,cs,v,X,R⟩ := Gns.realize (laws r)
  let a := fun p => atTime ht (hU p)
  let b := fun p => atTime ht (slim_mirror o (hU p))
  let F (w : ι → S V) := ∑ p, v (w p)
  refine ⟨H, ng, ip, cs, X, ![F a, F b], R.zero, R.add,
    fun s hs => ⟨R.norm s hs, R.sym s hs⟩, fun T hT => ?_⟩
  let s := (T-t)/2
  have hs : 0 ≤ s := by unfold s; linarith
  have pair (w : ι → S V) :
      ⟪F w, X (T-t) (F w)⟫_ℂ = ∑ p, ∑ q, K o G (τ s (w p)) (τ s (w q)) := by
    rw [show X (T-t) = X s * X s by rw [← R.add s hs s hs]; congr 1; unfold s; ring,
        mul_apply_eq_comp, ← R.sym s hs]
    simp only [F, map_sum, sum_inner, inner_sum, R.act s hs, R.gram]
    rw [Finset.sum_comm]
  rw [Fin.sum_univ_two]
  change gram o G U T = ⟪F a, X (T-t) (F a)⟫_ℂ + ⟪F b, X (T-t) (F b)⟫_ℂ
  rw [pair, pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have ord := both o (τ s (b p)).2 (τ s (b q)).2
  simp only [K, a, b, s, later ht hT, mirror_move] at ord ⊢
  congr 1
  symm
  refine same_corr ord (List.rel_append ?_ (same _ _))
  rw [fmove, fmove, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (double r _).imp fun e e' he => ⟨by simp only [he.1], he.2⟩

end
end TargetReconstruction.Cone
