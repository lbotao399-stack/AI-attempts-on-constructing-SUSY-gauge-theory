import YM.CF.Toron.Near
import YM.CF.Toron.Turn
import YM.CF.Toron.Skew
import YM.Wilson.Law

/-!
# Turning the links that cross a hyperplane

Fix two directions `a ≠ b`. The links in direction `a` that start on the hyperplane `x_a=0`
are multiplied by a small rotation. Its axis is that of the Wilson line in direction `b`
that starts at the same point. This map preserves the Haar measure. If all
plaquettes are small then it changes every plaquette by very little, because the
Wilson lines at neighbouring points are nearly conjugate.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open YM YM.RG Lattice Wilson SU MeasureTheory
open scoped Matrix.Norms.Frobenius BigOperators

/-- Distance of two elements of `SU(2)` in the Frobenius norm. -/
def far (u v : E) : ℝ := ‖fund u-fund v‖
namespace far
variable (u v w g : E)
lemma nonneg : 0 ≤ far u v := norm_nonneg _
@[simp] lemma self : far u u=0 := by simp [far]
lemma symm : far u v=far v u := norm_sub_rev _ _
lemma tri : far u w ≤ far u v+far v w := by
  unfold far; rw [show fund u-fund w=(fund u-fund v)+(fund v-fund w) by abel]; exact norm_add_le _ _
@[simp] lemma left : far (g*u) (g*v)=far u v := by
  unfold far; rw [fund_mul,fund_mul,← mul_sub]; exact Gauge.mul_frob_eq _ _ (fund_U g).1
@[simp] lemma right : far (u*g) (v*g)=far u v := by
  unfold far; rw [fund_mul,fund_mul,← sub_mul]; exact Gauge.frob_mul_eq _ _ (fund_U g).2
lemma inv : far u⁻¹ v⁻¹=far u v := by
  rw [← left (u⁻¹) (v⁻¹) u,← right _ _ v]; simp [symm]
lemma mul (u' v' : E) : far (u*u') (v*v') ≤ far u v+far u' v' := by
  refine (tri _ (v*u') _).trans ?_; simp
/-- A commutator is small of second order. -/
lemma conj (s p : E) : far (s*p*s⁻¹) p ≤ 2*far s 1*far p 1 := by
  have h : far (s*p*s⁻¹) p=far (s*p) (p*s) := by rw [← right (s*p*s⁻¹) p s]; simp
  rw [h]; unfold far; rw [fund_mul,fund_mul,fund_one]
  have e : fund s*fund p-fund p*fund s=(fund s-1)*(fund p-1)-(fund p-1)*(fund s-1) := by noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a := Matrix.frobenius_norm_mul (fund s-1) (fund p-1)
  have b := Matrix.frobenius_norm_mul (fund p-1) (fund s-1)
  linarith
end far

variable {n : Side}
/-- `k` steps in direction `b`. -/
abbrev straight (b : Axis) (k : ℕ) : Walk := List.replicate k (posDir b)
/-- The Wilson line in direction `b` through `x`. -/
def ring (b : Axis) (U : Config group n) (x : Site n) : E := travel U x (straight b n.val)
/-- The links that are turned. -/
def Seam (a : Axis) (e : Edge (Site n)) : Prop := e.2=a∧e.1 a=0
instance (a : Axis) : DecidablePred (Seam (n:=n) a) := fun _ => by unfold Seam; infer_instance
def shift (a b : Axis) (δ : ℝ) : Config group n → Config group n :=
  skew (Seam a) fun U e => turn δ (ring b U e.1)

lemma straight_local {U V : Config group n} (b : Axis) (h : ∀ x, U (x,b)=V (x,b)) (k : ℕ) (x : Site n) :
    travel U x (straight b k)=travel V x (straight b k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [straight,List.replicate_succ,travel,travel,ih,Step.pos_read,Step.pos_read,h]

lemma ring_cont (b : Axis) (x : Site n) : Continuous fun U : Config group n => ring b U x := continuous_travel _ _

theorem shift_preserves {a b : Axis} (h : a≠b) (δ : ℝ) :
    MeasurePreserving (shift (n:=n) a b δ) (prior group n) (prior group n) := by
  unfold prior shift
  refine skew_preserves group.probHaar (Seam a) _ ?_ ?_
  · exact measurable_pi_iff.mpr fun e => ((turn_cont δ).comp (ring_cont b e.1)).measurable
  · intro U V hU; funext e; congr 1
    exact straight_local b (fun x => hU _ fun hs => h hs.1.symm) _ _

lemma oriented_value {R K : Type*} [AddCommGroup R] [One R] [Group K] (U : Links R K) (x : Four R) (c d : Step) :
    travel U x (oriented c d)=c.read U x*d.read U (x+c.vec)*(d.read U x*c.read U (x+d.vec))⁻¹ := by
  have e1 : c.rev.read U (x+c.vec+d.vec)=(c.read U (x+d.vec))⁻¹ := by
    rw [show x+c.vec+d.vec=(x+d.vec)+c.vec by abel,Step.read_rev]
  have e2 : d.rev.read U (x+c.vec+d.vec+c.rev.vec)=(d.read U x)⁻¹ := by
    rw [show x+c.vec+d.vec+c.rev.vec=x+d.vec by rw [Step.vec_rev]; abel,Step.read_rev]
  unfold oriented; rw [travel,travel,travel,travel,travel,e1,e2,mul_one,mul_inv_rev,mul_assoc]

section estimate
variable {U : Config group n} {θ : ℝ}
/-- All plaquettes are at most `θ`. -/
def Flat (U : Config group n) (θ : ℝ) : Prop := ∀ x c d, far (travel U x (oriented c d)) 1 ≤ θ

lemma corner_swap (h : Flat U θ) (x : Site n) (c d : Step) :
    far (d.read U x*c.read U (x+d.vec)) (c.read U x*d.read U (x+c.vec)) ≤ θ := by
  have e := oriented_value U x c d
  have k := h x c d
  rw [e,← far.right _ _ (d.read U x*c.read U (x+d.vec))] at k
  rw [far.symm]; rwa [inv_mul_cancel_right,one_mul] at k

/-- Moving a straight line sideways. -/
lemma ladder (h : Flat U θ) (b : Axis) (d : Step) (k : ℕ) (x : Site n) :
    far (d.read U x*travel U (x+d.vec) (straight b k)) (travel U x (straight b k)*d.read U (x+k • step b)) ≤ k*θ := by
  induction k generalizing x with
  | zero => simp [travel]
  | succ k ih =>
    rw [straight,List.replicate_succ,travel,travel,Step.pos_read,Step.pos_read,Step.vec_pos]
    have a := corner_swap h x (posDir b) d
    rw [Step.pos_read,Step.pos_read,Step.vec_pos] at a
    have c := ih (x+step b)
    rw [show x+step b+k • step b=x+(k+1) • step b by rw [succ_nsmul]; abel] at c
    have e1 := far.right (d.read U x*U (x+d.vec,b)) (U (x,b)*d.read U (x+step b)) (travel U (x+step b+d.vec) (straight b k))
    have e2 := far.left (d.read U (x+step b)*travel U (x+step b+d.vec) (straight b k))
      (travel U (x+step b) (straight b k)*d.read U (x+(k+1) • step b)) (U (x,b))
    have t := far.tri (d.read U x*(U (x+d.vec,b)*travel U (x+d.vec+step b) (straight b k)))
      (U (x,b)*(d.read U (x+step b)*travel U (x+step b+d.vec) (straight b k)))
      (U (x,b)*travel U (x+step b) (straight b k)*d.read U (x+(k+1) • step b))
    rw [show x+d.vec+step b=x+step b+d.vec by abel] at t ⊢
    simp only [mul_assoc] at e1 e2 t ⊢
    rw [e1,e2] at t
    push_cast; linarith

lemma round (b : Axis) (x : Site n) : x+n.val • step b=x := by
  funext i; simp [step,Pi.single_apply]

lemma ring_near (h : Flat U θ) (b : Axis) (d : Step) (x : Site n) :
    far (d.read U x*ring b U (x+d.vec)*(d.read U x)⁻¹) (ring b U x) ≤ n.val*θ := by
  have k := ladder h b d n.val x
  rw [round] at k
  rw [← far.right _ _ (d.read U x)]; simpa [ring] using k

variable {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
include h0 h1
lemma turn_ring (h : Flat U θ) (b : Axis) (d : Step) (x : Site n) :
    far (d.read U x*turn δ (ring b U (x+d.vec))*(d.read U x)⁻¹) (turn δ (ring b U x)) ≤ 60*δ*(n.val*θ) := by
  rw [← turn_conj]
  exact (turn_sub h0 h1 _ _).trans (mul_le_mul_of_nonneg_left (ring_near h b d x) (by positivity))

variable (a b : Axis) (U δ)
omit h0 h1 in
/-- The factor of the link in direction `a` at `x`. -/
def factor (x : Site n) : E := if x a=0 then turn δ (ring b U x) else 1
omit h0 h1 in
lemma shift_at (x : Site n) : shift a b δ U (x,a)=factor (U:=U) (δ:=δ) a b x*U (x,a) := by
  unfold shift skew factor Seam; by_cases h : x a=0 <;> simp [h]
omit h0 h1 in
lemma shift_side {d : Step} (h : d.dir≠a) (x : Site n) : d.read (shift a b δ U) x=d.read U x := by
  have e (y : Site n) : shift a b δ U (y,d.dir)=U (y,d.dir) := if_neg fun hs => h hs.1
  unfold Step.read Step.used; split <;> simp only [e]
variable {U δ}
omit h0 h1 in
lemma factor_side {d : Step} (h : d.dir≠a) (x : Site n) : (x+d.vec : Site n) a=x a := by
  unfold Step.vec; split <;> simp [step,Pi.single_eq_of_ne h.symm]
lemma factor_near (x : Site n) : far (factor (U:=U) (δ:=δ) a b x) 1 ≤ 240*δ := by
  unfold factor; split
  · exact turn_near h0 h1 _
  · simp; positivity
lemma factor_turn (h : Flat U θ) (hθ : 0 ≤ θ) {d : Step} (hd : d.dir≠a) (x : Site n) :
    far (d.read U x*factor (U:=U) (δ:=δ) a b (x+d.vec)*(d.read U x)⁻¹) (factor (U:=U) (δ:=δ) a b x) ≤ 60*δ*(n.val*θ) := by
  unfold factor; rw [factor_side a hd]; split
  · exact turn_ring h0 h1 h b d x
  · simp; positivity

lemma cell_near (h : Flat U θ) (hθ : 0 ≤ θ) (x : Site n) (c d : Step) :
    far (travel (shift a b δ U) x (oriented c d)) (travel U x (oriented c d)) ≤ 540*n.val*δ*θ := by
  have hn : (1:ℝ) ≤ n.val := by exact_mod_cast n.property
  have hb : 60*δ*(n.val*θ)+480*δ*θ ≤ 540*n.val*δ*θ := by nlinarith [mul_nonneg h0 hθ,mul_le_mul_of_nonneg_right hn (mul_nonneg h0 hθ)]
  have hp : 0 ≤ 480*δ*θ := by positivity
  have main (x : Site n) (c d : Step) (hc : c.dir=a) (hd : d.dir≠a) :
      far (travel (shift a b δ U) x (oriented c d)) (travel U x (oriented c d)) ≤ 540*n.val*δ*θ := by
    rw [oriented_value,oriented_value,shift_side U δ a b hd,shift_side U δ a b hd]
    rcases c with ⟨c,_|_⟩
    · obtain rfl : c=a := hc
      change far (shift c b δ U (x,c)*d.read U (x+step c)*(d.read U x*shift c b δ U (x+d.vec,c))⁻¹)
        (U (x,c)*d.read U (x+step c)*(d.read U x*U (x+d.vec,c))⁻¹) ≤ _
      rw [shift_at,shift_at]
      set s := factor (U:=U) (δ:=δ) c b x
      set s' := factor (U:=U) (δ:=δ) c b (x+d.vec)
      set P := U (x,c)*d.read U (x+step c)*(d.read U x*U (x+d.vec,c))⁻¹ with hP
      have e : s*U (x,c)*d.read U (x+step c)*(d.read U x*(s'*U (x+d.vec,c)))⁻¹=s*P*(d.read U x*s'*(d.read U x)⁻¹)⁻¹ := by
        rw [hP]; group
      rw [e]
      have k1 := far.tri (s*P*(d.read U x*s'*(d.read U x)⁻¹)⁻¹) (s*P*s⁻¹) P
      rw [far.left,far.inv] at k1
      have k2 := factor_turn (δ:=δ) h0 h1 c b h hθ hd x
      have k3 := far.conj s P
      have k4 : far P 1 ≤ θ := by have := h x (posDir c) d; rwa [oriented_value] at this
      have k5 := factor_near (U:=U) (δ:=δ) h0 h1 c b x
      have k6 := mul_le_mul k5 k4 (far.nonneg _ _) (by positivity)
      refine k1.trans ((add_le_add k2 (k3.trans ?_)).trans hb); linarith
    · obtain rfl : c=a := hc
      change far ((shift c b δ U (x-step c,c))⁻¹*d.read U (x+ -step c)*(d.read U x*(shift c b δ U (x+d.vec-step c,c))⁻¹)⁻¹)
        ((U (x-step c,c))⁻¹*d.read U (x+ -step c)*(d.read U x*(U (x+d.vec-step c,c))⁻¹)⁻¹) ≤ _
      rw [shift_at,shift_at,← sub_eq_add_neg,show x+d.vec-step c=x-step c+d.vec by abel]
      set y := x-step c
      set s := factor (U:=U) (δ:=δ) c b y
      set s' := factor (U:=U) (δ:=δ) c b (y+d.vec)
      have e1 : (s*U (y,c))⁻¹*d.read U y*(d.read U x*(s'*U (y+d.vec,c))⁻¹)⁻¹=
          ((U (y,c))⁻¹*(s⁻¹*(d.read U y*s')))*(U (y+d.vec,c)*(d.read U x)⁻¹) := by group
      have e2 : (U (y,c))⁻¹*d.read U y*(d.read U x*(U (y+d.vec,c))⁻¹)⁻¹=
          ((U (y,c))⁻¹*(s⁻¹*(s*d.read U y)))*(U (y+d.vec,c)*(d.read U x)⁻¹) := by group
      rw [e1,e2,far.right,far.left,far.left,← far.right _ _ (d.read U y)⁻¹,mul_inv_cancel_right]
      exact (factor_turn (δ:=δ) h0 h1 c b h hθ hd y).trans (by linarith)
  have hz : 0 ≤ 540*n.val*δ*θ := by positivity
  by_cases hc : c.dir=a <;> by_cases hd : d.dir=a
  · have one (W : Config group n) : travel W x (oriented c d)=1 := by
      rcases c with ⟨c,p⟩; rcases d with ⟨d,q⟩
      obtain rfl : c=a := hc
      obtain rfl : d=c := hd
      by_cases e : p=q
      · subst e; rw [oriented_value,mul_inv_cancel]
      · obtain rfl : q= !p := by cases p <;> cases q <;> simp_all
        rw [oriented_value,show (⟨d,!p⟩:Step)=(⟨d,p⟩:Step).rev from rfl,Step.read_rev]
        set k : Step := ⟨d,p⟩
        have e2 : k.rev.read W x=(k.read W (x+k.rev.vec))⁻¹ := by
          have := Step.read_rev k W (x+k.rev.vec)
          rwa [show x+k.rev.vec+k.vec=x by rw [Step.vec_rev]; abel] at this
        rw [e2]; group
    rw [one,one,far.self]; exact hz
  · exact main x c d hc hd
  · rw [oriented_swap d c,oriented_swap d c,far.inv]; exact main x d c hd hc
  · rw [oriented_value,oriented_value,shift_side U δ a b hd,shift_side U δ a b hd,shift_side U δ a b hc,shift_side U δ a b hc,far.self]
    exact hz

lemma walk_near (x : Site n) (w : Walk) : far (travel (shift a b δ U) x w) (travel U x w) ≤ 240*δ*w.length := by
  induction w generalizing x with
  | nil => simp [travel]
  | cons d w ih =>
    have hs : far (d.read (shift a b δ U) x) (d.read U x) ≤ 240*δ := by
      by_cases hd : d.dir=a
      · rcases d with ⟨d,_|_⟩
        · obtain rfl : d=a := hd
          change far (shift d b δ U (x,d)) (U (x,d)) ≤ _
          rw [shift_at]; simpa using (far.right (factor (U:=U) (δ:=δ) d b x) 1 (U (x,d))).trans_le (factor_near h0 h1 d b x)
        · obtain rfl : d=a := hd
          change far (shift d b δ U (x-step d,d))⁻¹ (U (x-step d,d))⁻¹ ≤ _
          rw [far.inv,shift_at]; simpa using (far.right (factor (U:=U) (δ:=δ) d b (x-step d)) 1 (U (x-step d,d))).trans_le (factor_near h0 h1 d b _)
      · rw [shift_side U δ a b hd,far.self]; positivity
    rw [travel,travel,List.length_cons]; push_cast
    refine (far.mul _ _ _ _).trans ((add_le_add hs (ih _)).trans_eq (by ring))
end estimate
end YM.CF.Toron
end
