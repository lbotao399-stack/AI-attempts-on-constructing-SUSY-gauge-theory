import TargetReconstruction.Periodic.WordNGroup
import TargetReconstruction.Periodic.WordNNice

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


variable {α β : Type} {δ D : ℝ}

def pull (R : Iso) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv f

theorem pull_apply (R : Iso) (f : Test) (x : Space) : pull R f x = f (R x) := rfl

theorem pull_supp {R : Iso} {f : Test} {x : Space} (hx : x ∈ tsupport (pull R f)) :
    R x ∈ tsupport f := tsupport_comp_subset_preimage f R.continuous hx

theorem nice_iso {w : Word α} (hw : Nice D δ w) {R : Iso} (hr : Signed R)
    (F : α × Test → β × Test) (hf : ∀ e x, x ∈ tsupport (F e).2 → R x ∈ tsupport e.2) :
    Nice D δ (w.map F) where
  inside := by
    simp only [List.forall_mem_map]
    intro e he x hx j
    obtain ⟨k,hk⟩ := hr.symm j
    simpa using (hk (R x)).trans_le (hw.inside e he _ (hf e x hx) k)
  sep := by
    rw [List.pairwise_map]
    refine hw.sep.imp fun {a b} h x hx y hy => ?_
    have := h _ (hf a x hx) _ (hf b y hy)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}

def backField (o : Ops V) (g : SL2 × SL2) (R : Iso) (e : V × Test) : V × Test :=
  (o.rot g⁻¹ e.1, pull R e.2)

theorem rot_mul (o : Ops V) (g h : SL2 × SL2) (v : V) :
    o.rot g (o.rot h v) = o.rot (g*h) v := by rw [map_mul]; rfl

@[simp] theorem rot_one (o : Ops V) (v : V) : o.rot 1 v = v := by rw [map_one]; rfl

theorem back_rot (o : Ops V) (g : SL2 × SL2) (R : Iso) (v : V) (f : Test) :
    backField o g R (o.rot g v,f) = (v,pull R f) := by
  simp [backField]

theorem turn_back (h : PeriodicLaws o d S) {A B : SL2} {R : Iso} (l : Lift A B R)
    (hd : 0 < δ) {w : Word V} (hw : Nice (d i) δ w) :
    S i w = S i (w.map (backField o (A,B) R)) := by
  apply h.rotation i A B l.angle _ _ (sep hd (nice_iso hw l.signed _ (fun _ _ hx => pull_supp hx)))
  clear hw
  induction w with
  | nil => exact .nil
  | cons e w ih =>
    refine .cons ⟨?_, ?_⟩ ih
    · simp only [backField, rot_mul, mul_inv_cancel, rot_one]
    · intro x y hy
      rw [quat_inj (hy.trans (l.turn x).symm)]
      rfl

/-- In one slot the value is a linear function of the label. -/
def slot (h : PeriodicLaws o d S) {u w : Word V} {f : Test} {v : V}
    (hs : Separate (d i) (u ++ (v,f) :: w)) : V →ₗ[ℂ] ℂ where
  toFun x := S i (u ++ (x,f) :: w)
  map_add' x y := by simpa using h.linear_label i u w 1 x y f (sep_label hs)
  map_smul' z x := by
    have he := h.linear_label i u w 1 (0:V) 0 f (sep_label hs)
    simp at he
    simpa [he] using h.linear_label i u w z x 0 f (sep_label hs)

/-- Equality of labels when tested in any slot in the box. -/
def Same (D : ℝ) (s : Word V → ℂ) (v v' : V) : Prop :=
  ∀ ⦃δ : ℝ⦄ (u w : Word V) (f : Test), 0 < δ → Nice D δ (u ++ (v,f) :: w) →
    s (u ++ (v,f) :: w) = s (u ++ (v',f) :: w)

variable {v v' v'' : V}

theorem same_null (h : PeriodicLaws o d S) (hn : NullAt (d i) (S i) (v - v')) :
    Same (d i) (S i) v v' := by
  intro δ u w f hd hw
  have hs := sep hd hw
  have he : slot h hs (v-v') = 0 := hn u w f (sep_label hs)
  rw [map_sub, sub_eq_zero] at he
  exact he

omit [AddCommGroup V] [Module ℂ V] in
theorem Same.trans (a : Same (d i) (S i) v v') (b : Same (d i) (S i) v' v'') :
    Same (d i) (S i) v v'' := fun ⦃_⦄ u w f hd hw =>
  (a u w f hd hw).trans (b u w f hd (nice_slot hw (Set.Subset.refl _)))

theorem Same.rot (he : Same (d i) (S i) v v') (h : PeriodicLaws o d S) (A B : Q) :
    Same (d i) (S i) (o.rot (A.val,bar B.val) v) (o.rot (A.val,bar B.val) v') := by
  obtain ⟨R,l⟩ := liftPair A B
  intro δ u w f hd hw
  have ht := nice_iso hw l.signed (backField o (A.val,bar B.val) R) (fun _ _ hx => pull_supp hx)
  rw [turn_back h l hd hw, turn_back h l hd (nice_slot (b := (o.rot (A.val,bar B.val) v', f)) hw (Set.Subset.refl _))]
  simp only [List.map_append, List.map_cons, back_rot] at ht ⊢
  exact he _ _ _ hd ht

/-- Parity projections, with the odd part indexed by true. -/
def part (o : Ops V) (b : Bool) (x : V) : V :=
  (2:ℂ)⁻¹ • (x + if b then -o.par x else o.par x)

theorem parts (o : Ops V) (v : V) : part o false v + part o true v = v := by
  simp [part]; module

theorem par_par (o : Ops V) (v : V) : o.par (o.par v) = v := by
  rw [Ops.par, rot_mul, show ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 by ext <;> simp, rot_one]

theorem par_rot (o : Ops V) (g : SL2 × SL2) (v : V) :
    o.par (o.rot g v) = o.rot g (o.par v) := by
  rw [Ops.par, rot_mul, rot_mul, show ((-1,-1) : SL2 × SL2) * g = g * (-1,-1) by
    apply Prod.ext <;> simp]

def Homog (o : Ops V) (v : V) := o.par v = v ∨ o.par v = -v

theorem homog_part (o : Ops V) (b : Bool) (v : V) : Homog o (part o b v) := by
  cases b
  · left; simp [part, par_par, add_comm]
  · right; simp [part, par_par]

theorem star_part (h : PeriodicLaws o d S) (i : ℕ) (b : Bool) (v : V) :
    Same (d i) (S i) (o.star (part o b v)) (part o b (o.star v)) := by
  obtain ⟨R,l⟩ := liftPair minusQ minusQ
  change Lift (-1) (bar (-1)) R at l
  rw [bar_minus] at l
  have c : IsConj (-1) (-1) := by rw [IsConj, ← bar_val, bar_minus]
  have ht : Same (d i) (S i) (o.star (o.par v)) (o.par (o.star v)) :=
    same_null h (h.star_rot i _ _ _ _ l.angle c c v)
  intro δ u w f hd hw
  let L := slot h (sep hd hw)
  have e : L (o.star (o.par v)) = L (o.par (o.star v)) :=
    ht u w f hd (nice_slot hw (Set.Subset.refl _))
  change L _ = L _
  cases b <;> simp [part, e, map_ofNat]

theorem part_same (h : PeriodicLaws o d S) (he : Same (d i) (S i) v v') (b : Bool) :
    Same (d i) (S i) (part o b v) (part o b v') := by
  have ht := he.rot h minusQ minusQ
  change Same _ _ (o.rot (-1,bar (-1)) v) (o.rot (-1,bar (-1)) v') at ht
  rw [bar_minus] at ht
  intro δ u w f hd hw
  let L := slot h (sep hd hw)
  have e : L v = L v' := he u w f hd (nice_slot hw (Set.Subset.refl _))
  have e' : L (o.par v) = L (o.par v') := ht u w f hd (nice_slot hw (Set.Subset.refl _))
  change L _ = L _
  cases b <;> simp [part,e,e']

abbrev Label (V : Type) := V × Bool × Q × Q × Bool

def theta (μ : Fin 4) : Label V → Label V
  | (v,b,A,B,t) => (v,b,leftQ μ B,(leftQ μ).symm A,!t)

omit [AddCommGroup V] [Module ℂ V] in
theorem invol (μ : Fin 4) (a : Label V) : theta μ (theta μ a) = a := by
  rcases a with ⟨v,b,A,B,t⟩
  simp [theta]

def base (o : Ops V) (b t : Bool) (v : V) := part o b (if t then o.star v else v)

def rho (o : Ops V) : Label V → V
  | (v,b,A,B,t) => o.rot (A.val,bar B.val) (base o b t v)

theorem homog (o : Ops V) (a : Label V) : Homog o (rho o a) := by
  rcases a with ⟨v,b,A,B,t⟩
  unfold Homog
  simp only [rho, base, par_rot]
  rcases homog_part o b (if t then o.star v else v) with e|e <;> simp [e]

theorem star_base (h : PeriodicLaws o d S) (i : ℕ) (b t : Bool) (v : V) :
    Same (d i) (S i) (o.star (base o b t v)) (base o b (!t) v) := by
  cases t
  · exact star_part h i b v
  · exact (star_part h i b (o.star v)).trans (part_same h (same_null h (h.star_star i v)) b)

def turned (o : Ops V) (μ : Fin 4) (a : Label V) : V :=
  o.rot (q μ,1)⁻¹ (rho o a)

theorem turned_eq (o : Ops V) (μ : Fin 4) (v : V) (b : Bool) (A B : Q) (t : Bool) :
    turned o μ (v,b,A,B,t) =
      o.rot (((leftQ μ).symm A).val,bar B.val) (base o b t v) := by
  simp [turned, rho, rot_mul, right_val, Prod.mk_mul_mk, Prod.inv_mk]

/-- After turning the normal to the time axis, a mirror acts by the adjoint. -/
theorem star_turned (h : PeriodicLaws o d S) (i : ℕ) (μ : Fin 4) (a : Label V) :
    Same (d i) (S i) (o.star (turned o μ a)) (turned o μ (theta μ a)) := by
  rcases a with ⟨v,b,A,B,t⟩
  simp only [theta, turned_eq, Equiv.symm_apply_apply]
  obtain ⟨_,l⟩ := liftPair ((leftQ μ).symm A) B
  have c : IsConj (bar B.val) B.val := by rw [IsConj, ← bar_val, bar_bar]
  exact (same_null h (h.star_rot i _ _ _ _ l.angle c (bar_val _) _)).trans
    ((star_base h i b t v).rot h B ((leftQ μ).symm A))

end WordN
end
end TargetReconstruction.Periodic
