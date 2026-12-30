import YM.RG.PathActions

/-!
# Nearby gauge fields have nearly the same action

Two gauge fields `U` and `V` are close if their transports along a walk differ by at most `δ`
times its length, and their curvatures in every plaquette differ by at most `ε`. If all
plaquettes are smaller than `θ`, then the effective action `PathData.inChannels` of `U` and `V`
differs by at most a constant times `n⁴ (β+1) θ ε`.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open YM YM.RG Lattice Wilson Finset
open scoped Matrix.Norms.Frobenius BigOperators
variable {G : Gauge} {n : Side}

/-- Two gauge fields with small plaquettes and nearly equal transports. -/
structure Near (U V : Config G n) (ε θ : ℝ) : Prop where
  pos : 0 ≤ ε
  small : 0 ≤ θ
  one : θ ≤ 1
  walk (x : Site n) (w : Walk) : 2*θ*‖G.mat (travel U x w)-G.mat (travel V x w)‖ ≤ ε*w.length
  cell (x : Site n) (a b : Step) :
    ‖G.mat (travel U x (oriented a b))-G.mat (travel V x (oriented a b))‖ ≤ ε*G.colorScale
  left (x : Site n) (a b : Step) : G.chord (travel U x (oriented a b)) ≤ θ
  right (x : Site n) (a b : Step) : G.chord (travel V x (oriented a b)) ≤ θ

lemma curvature_sub (u v : G.El) : ‖G.curvature u-G.curvature v‖ ≤ ‖G.mat u-G.mat v‖/G.colorScale := by
  unfold Gauge.curvature
  rw [← map_sub,← smul_sub]
  refine (G.project_norm _).trans (div_le_div_of_nonneg_right ?_ G.colorScale_pos.le)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h : ‖G.mat u-G.mat u⁻¹-(G.mat v-G.mat v⁻¹)‖ ≤ ‖G.mat u-G.mat v‖+‖G.mat u-G.mat v‖ := by
    have e : G.mat u-G.mat u⁻¹-(G.mat v-G.mat v⁻¹)=(G.mat u-G.mat v)-star (G.mat u-G.mat v) := by
      rw [star_sub,G.mat_inv,G.mat_inv]; abel
    rw [e]; refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Matrix.star_eq_conjTranspose,Matrix.frobenius_norm_conjTranspose]
  linarith

lemma adjoint_sub (u v : G.El) (c : G.Color) :
    ‖G.adjoint u c-G.adjoint v c‖ ≤ 2*‖G.mat u-G.mat v‖*‖c‖ := by
  apply le_of_mul_le_mul_left _ G.colorScale_pos
  rw [← G.colorMat_norm,map_sub,G.mat_adjoint,G.mat_adjoint]
  set X := G.colorMat c with hX
  have hc : ‖X‖=G.colorScale*‖c‖ := G.colorMat_norm c
  have e : G.conjugate u X-G.conjugate v X=(G.mat u-G.mat v)*X*star (G.mat u)+G.mat v*(X*star (G.mat u-G.mat v)) := by
    unfold Gauge.conjugate; rw [star_sub]; noncomm_ring
  have s (A : G.Mat) : ‖star A‖=‖A‖ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.frobenius_norm_conjTranspose]
  have a : ‖(G.mat u-G.mat v)*X*star (G.mat u)‖=‖(G.mat u-G.mat v)*X‖ := by
    rw [Gauge.frob_mul_eq]; simp
  have b : ‖G.mat v*(X*star (G.mat u-G.mat v))‖=‖X*star (G.mat u-G.mat v)‖ := by
    rw [Gauge.mul_frob_eq]; exact G.mat_star_mul v
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [a,b]
  have h1 := Matrix.frobenius_norm_mul (G.mat u-G.mat v) X
  have h2 := Matrix.frobenius_norm_mul X (star (G.mat u-G.mat v))
  rw [s] at h2; rw [hc] at h1 h2
  nlinarith

namespace Near
variable {U V : Config G n} {ε θ : ℝ} (h : Near U V ε θ)
include h

lemma pull (s : Signed) (b : Site n) : Near (pull s b U) (pull s b V) ε θ := by
  have e (x : Site n) (c d : Step) (W : Config G n) :
      travel (Lattice.pull s b W) x (oriented c d)=travel W (affine s b x) (oriented (c.rotate s) (d.rotate s)) := by
    rw [travel_pull]; congr 1; simp [oriented,Lattice.Step.rev_rotate]
  refine ⟨h.pos,h.small,h.one,fun x w => ?_,fun x c d => ?_,fun x c d => ?_,fun x c d => ?_⟩
  · rw [travel_pull,travel_pull]; simpa using h.walk (affine s b x) (w.map (·.rotate s))
  · rw [e,e]; exact h.cell _ _ _
  · rw [e]; exact h.left _ _ _
  · rw [e]; exact h.right _ _ _

omit h in
lemma face_oriented (W : Config G n) (p : Face (Per n)) :
    faceValue W p=travel W p.1 (oriented (posDir p.2.val.1) (posDir p.2.val.2)) := rfl

lemma curv (p : Face (Per n)) : ‖G.curvature (faceValue U p)-G.curvature (faceValue V p)‖ ≤ ε :=
  (curvature_sub _ _).trans ((div_le_iff₀ G.colorScale_pos).mpr (h.cell p.1 _ _))
lemma chord_sub (p : Face (Per n)) : |G.chord (faceValue U p)-G.chord (faceValue V p)| ≤ ε := by
  unfold Gauge.chord
  rw [← sub_div,abs_div,abs_of_pos (show 0<Real.sqrt G.repDim from G.colorScale_pos)]
  refine (div_le_iff₀ G.colorScale_pos).mpr (le_trans ?_ (h.cell p.1 (posDir p.2.val.1) (posDir p.2.val.2)))
  have := abs_norm_sub_norm_le (G.mat (faceValue U p)-1) (G.mat (faceValue V p)-1)
  rwa [sub_sub_sub_cancel_right] at this
lemma face_left (p : Face (Per n)) : G.chord (faceValue U p) ≤ θ := h.left p.1 _ _
lemma face_right (p : Face (Per n)) : G.chord (faceValue V p) ≤ θ := h.right p.1 _ _

omit h in
lemma slot_eval (a : Slot) (W : Config G n) (x : Site n) : a.atSite W x=
    G.adjoint (travel W x a.walk) (G.curvature (faceValue W (wrap n a.offset+x,a.plaq))) := by
  unfold Slot.atSite Slot.eval faceValue
  rw [travel_at,travel_at,map_zero,zero_add]
omit h in
lemma slot_small {W : Config G n} (hW : ∀ p, G.chord (faceValue W p) ≤ θ) (a : Slot) (x : Site n) : ‖a.atSite W x‖ ≤ θ := by
  rw [slot_eval,G.norm_adjoint]; exact (G.curvature_norm _).trans (hW _)
lemma slot (a : Slot) (x : Site n) : ‖a.atSite U x-a.atSite V x‖ ≤ ε*a.length := by
  rw [slot_eval,slot_eval]
  set p : Face (Per n) := (wrap n a.offset+x,a.plaq)
  have e : G.adjoint (travel U x a.walk) (G.curvature (faceValue U p))-G.adjoint (travel V x a.walk) (G.curvature (faceValue V p))=
      G.adjoint (travel U x a.walk) (G.curvature (faceValue U p)-G.curvature (faceValue V p))+
      (G.adjoint (travel U x a.walk) (G.curvature (faceValue V p))-G.adjoint (travel V x a.walk) (G.curvature (faceValue V p))) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [G.norm_adjoint]
  have h1 := h.curv p
  have h2 := adjoint_sub (travel U x a.walk) (travel V x a.walk) (G.curvature (faceValue V p))
  have h3 := h.walk x a.walk
  have h4 : ‖G.curvature (faceValue V p)‖ ≤ θ := (G.curvature_norm _).trans (h.face_right p)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*‖G.mat (travel U x a.walk)-G.mat (travel V x a.walk)‖ by positivity)
  have h6 : (a.length:ℝ)=a.walk.length+4 := by unfold Slot.length; push_cast; ring
  rw [h6]; nlinarith [h.pos]

omit h in
/-- Difference of two products of numbers of size at most `θ`. -/
lemma prod_sub {k : ℕ} (x y : Fin k → ℝ) (e : Fin k → ℝ) (hθ : 0 ≤ θ) (hx : ∀ i, |x i| ≤ θ) (hy : ∀ i, |y i| ≤ θ)
    (he : ∀ i, |x i-y i| ≤ e i) : |∏ i,x i-∏ i,y i| ≤ θ^(k-1)*∑ i,e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.sum_univ_succ]
    have hi := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => e i.succ) (fun i => hx _) (fun i => hy _) (fun i => he _)
    have hp : |∏ i : Fin k,x i.succ| ≤ θ^k := by
      rw [Finset.abs_prod]; exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hx _).trans_eq (by simp)
    have h0 : 0 ≤ ∑ i : Fin k,e i.succ := Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (he _)
    have ee : x 0*∏ i : Fin k,x i.succ-y 0*∏ i : Fin k,y i.succ=
      (x 0-y 0)*∏ i : Fin k,x i.succ+y 0*(∏ i : Fin k,x i.succ-∏ i : Fin k,y i.succ) := by ring
    rw [ee]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,Nat.add_sub_cancel,mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm (θ^k)]; exact mul_le_mul (he 0) hp (abs_nonneg _) ((abs_nonneg _).trans (he 0))
    · refine (mul_le_mul (hy 0) hi (abs_nonneg _) hθ).trans ?_
      rcases k with _|k
      · simp
      · rw [← mul_assoc,Nat.add_sub_cancel,← pow_succ']

omit h in
lemma coord (c : G.Color) (j : G.ColorIndex) : |c j| ≤ ‖c‖ := by
  simpa using PiLp.norm_apply_le c j

variable {k : ℕ} (a : Atom G k)
lemma unmasked (x : Site n) : |a.unmasked U x-a.unmasked V x| ≤ a.magnitude*(θ^(k-1)*(ε*a.length)) := by
  unfold Atom.unmasked Atom.poly Atom.magnitude
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (prod_sub _ _ (fun i => ε*(a.leg i).length) h.small (fun i => (coord _ _).trans (slot_small h.face_left _ x))
    (fun i => (coord _ _).trans (slot_small h.face_right _ x)) fun i => ?_).trans_eq ?_
  · exact (coord ((a.leg i).atSite U x-(a.leg i).atSite V x) (b i)).trans (h.slot _ x)
  · unfold Atom.length; push_cast; simp only [Finset.mul_sum]

omit h in
lemma healthy {W : Config G n} {t : ℝ} (hW : ∀ p, G.chord (faceValue W p) ≤ θ) (ht : θ ≤ t) (X : Support n) :
    Healthy t X W := by
  have e : flags t W=∅ := by
    ext x; rw [flags_spec]; simp only [Finset.notMem_empty,iff_false]
    rintro ⟨p,-,hp⟩; exact not_lt.mpr ((hW p).trans ht) hp
  unfold Healthy; rw [e]; exact Finset.disjoint_empty_right _

omit h in
lemma length_budget {σ : ℝ} (hσ : 0<σ) (l : ℝ) : l ≤ Real.exp (σ*l)/σ := by
  rw [le_div_iff₀ hσ]; nlinarith [Real.add_one_le_exp (σ*l)]

lemma placed (p : BudgetPoint) (ht : θ ≤ p.threshold) {σ : ℝ} (hσ : 0<σ) (x : Site n) :
    |a.placed p U x-a.placed p V x| ≤ θ^(k-1)*ε/σ*a.budget σ := by
  unfold Atom.placed
  rw [masked_eq _ _ _ _ (healthy h.face_left ht _),masked_eq _ _ _ _ (healthy h.face_right ht _)]
  refine (h.unmasked a x).trans ?_
  have h1 := length_budget hσ (a.length:ℝ)
  have h2 : 0 ≤ a.magnitude := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ θ^(k-1)*ε := mul_nonneg (pow_nonneg h.small _) h.pos
  unfold Atom.budget
  calc a.magnitude*(θ^(k-1)*(ε*a.length))=a.magnitude*(θ^(k-1)*ε)*a.length := by ring
    _ ≤ a.magnitude*(θ^(k-1)*ε)*(Real.exp (σ*a.length)/σ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h3)
    _ = _ := by ring

omit h in
/-- Two dominated series whose terms are close have close sums. -/
lemma series {f g : ℕ → ℝ} {b : ℕ → ℝ} {A C : ℝ} (hf : Summable f) (hg : Summable g) (hb : SumBudget b C) (hA : 0 ≤ A)
    (hh : ∀ i, |f i-g i| ≤ A*b i) : |∑' i,f i-∑' i,g i| ≤ A*C := by
  rw [← hf.tsum_sub hg]
  have hs := hb.2.1.mul_left A
  refine ((Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded hs.hasSum fun i => (Real.norm_eq_abs _).le.trans (hh i))).trans ?_
  rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb.2.2 hA

lemma atoms (F : ℕ → Atom G k) (p : BudgetPoint) (ht : θ ≤ p.threshold) {σ C : ℝ} (hσ : 0<σ)
    (hF : SumBudget (fun i => (F i).budget σ) C) (x : Site n) :
    |PathData.atomSeries F p U x-PathData.atomSeries F p V x| ≤ θ^(k-1)*ε/σ*C := by
  have hs (W : Config G n) : Summable fun i => (F i).placed p W x := by
    obtain ⟨b,hb,hh⟩ := PathData.atom_dominated F p x hσ hF
    exact Summable.of_norm_bounded hb fun i => (Real.norm_eq_abs _).le.trans (hh i W)
  exact series (hs U) (hs V) hF (div_nonneg (mul_nonneg (pow_nonneg h.small _) h.pos) hσ.le) fun i => h.placed _ p ht hσ x

section action
variable (R : PathData G) {c : Clip} {σ C Λ : ℝ} (B : R.Bounds c σ C Λ)
include B

omit h in
lemma ell_small {W : Config G n} (hθ : 0 ≤ θ) (hW : ∀ p, G.chord (faceValue W p) ≤ θ) (p : Face (Per n)) :
    ‖R.ell W p‖ ≤ θ*C := by
  have hb := B.rows p.2
  refine (tsum_of_norm_bounded (hb.2.1.mul_left θ).hasSum fun i => ?_).trans ?_
  · unfold PathData.ellTerms
    rw [norm_smul,Real.norm_eq_abs,mul_comm θ]
    refine mul_le_mul ?_ (slot_small hW _ _) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg B.width.le (by positivity)))
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb.2.2 hθ

lemma ell_sub (p : Face (Per n)) : ‖R.ell U p-R.ell V p‖ ≤ ε/σ*C := by
  have hb := B.rows p.2
  have hs (W : Config G n) : Summable fun i => R.ellTerms p i W := by
    obtain ⟨b,hb,hh⟩ := R.ell_dominated B p
    exact Summable.of_norm_bounded hb fun i => hh i W
  unfold PathData.ell
  rw [← (hs U).tsum_sub (hs V)]
  refine (tsum_of_norm_bounded (hb.2.1.mul_left (ε/σ)).hasSum fun i => ?_).trans ?_
  · unfold PathData.ellTerms
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h.slot _ _) (abs_nonneg _)).trans ?_
    have h1 := length_budget B.width ((R.row p.2 i).2.length:ℝ)
    calc |(R.row p.2 i).1| * (ε*(R.row p.2 i).2.length)=(|(R.row p.2 i).1| * ε)*(R.row p.2 i).2.length := by ring
      _ ≤ (|(R.row p.2 i).1| * ε)*(Real.exp (σ*(R.row p.2 i).2.length)/σ) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) h.pos)
      _ = _ := by ring
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb.2.2 (div_nonneg h.pos B.width.le)

omit h B in
lemma sq_sub {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hya : y ≤ a) (hb : |x-y| ≤ b) :
    |x^2-y^2| ≤ 2*a*b := by
  have e : x^2-y^2=(x+y)*(x-y) := by ring
  rw [e,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul (by linarith) hb (abs_nonneg _) (by linarith)

omit h in
lemma paths_nonneg (p : PlaqAxes) : 0 ≤ C := (tsum_nonneg (B.rows p).1).trans (B.rows p).2.2

lemma base (p : BudgetPoint) (ht : θ ≤ p.threshold) (x : Face (Per n)) :
    |R.baseTerm c p U x-R.baseTerm c p V x| ≤ θ*ε*(c.direct+C^2/σ) := by
  have hk (W : Config G n) (hW : ∀ q, G.chord (faceValue W q) ≤ θ) : PathData.kept c p.threshold x.1 W := fun q =>
    (hW q).trans (ht.trans (le_mul_of_one_le_right (h.small.trans ht) (Real.one_le_exp
      (div_nonneg (Nat.cast_nonneg _) c.radius_pos.le))))
  unfold PathData.baseTerm PathData.clipped
  rw [if_pos (hk U h.face_left),if_pos (hk V h.face_right),if_pos ((h.face_left x).trans ht),if_pos ((h.face_right x).trans ht)]
  have h1 := sq_sub (G.chord_nonneg _) (G.chord_nonneg _) (h.face_left x) (h.face_right x) (h.chord_sub x)
  have h2 := sq_sub (norm_nonneg _) (norm_nonneg _) (ell_small R B h.small h.face_left x) (ell_small R B h.small h.face_right x)
    ((abs_norm_sub_norm_le _ _).trans (h.ell_sub R B x))
  have e : c.direct*G.chord (faceValue U x)^2/2+‖R.ell U x‖^2/2-(c.direct*G.chord (faceValue V x)^2/2+‖R.ell V x‖^2/2)=
      c.direct/2*(G.chord (faceValue U x)^2-G.chord (faceValue V x)^2)+1/2*(‖R.ell U x‖^2-‖R.ell V x‖^2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hd := c.quadratic_pos
  rw [abs_mul,abs_mul,abs_of_pos (half_pos hd),abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h3 := mul_le_mul_of_nonneg_left h1 (half_pos hd).le
  have h4 : θ*ε*(c.direct+C^2/σ)=c.direct/2*(2*θ*ε)+1/2*(2*(θ*C)*(ε/σ*C)) := by ring
  rw [h4]; linarith

/-- The constant in the comparison of two actions. -/
def rateOf (c : Clip) (σ C Λ : ℝ) : ℝ := 6*(c.direct+C^2/σ)+(2*C+Λ)/σ

theorem principal (hΛ : 0 ≤ Λ) (p : BudgetPoint) (ht : θ ≤ p.threshold) {β : ℝ} (hβ : 0 ≤ β) :
    |R.principal c p β U-R.principal c p β V| ≤ (n.val:ℝ)^4*(β+1)*(θ*ε)*rateOf c σ C Λ := by
  have hq : PlaqAxes := ⟨(0,1),by decide⟩
  have hC : 0 ≤ C := paths_nonneg R B hq
  have hσ := B.width
  have hd := c.quadratic_pos
  have h0 : 0 ≤ θ*ε := mul_nonneg h.small h.pos
  have hθ2 : θ^2 ≤ θ := by nlinarith [h.small,h.one]
  have hθ3 : θ^3 ≤ θ := by nlinarith [h.small,h.one,pow_nonneg h.small 2]
  have b1 := fun x => h.base R B p ht x
  have b2 := fun x => h.atoms R.cubic p ht hσ B.three x
  have b3 := fun x => h.atoms R.quartic p ht hσ B.four x
  have b4 := fun x => h.atoms R.loop p ht hσ B.two x
  have cs : (Fintype.card (Site n):ℝ)=(n.val:ℝ)^4 := by rw [site_card]; push_cast; ring
  have cp : Fintype.card PlaqAxes=6 := by decide
  have cf : (Fintype.card (Face (Per n)):ℝ)=(n.val:ℝ)^4*6 := by
    rw [show Fintype.card (Face (Per n))=Fintype.card (Site n)*Fintype.card PlaqAxes from Fintype.card_prod _ _,cp]
    push_cast; rw [cs]
  have s1 : |∑ x,R.baseTerm c p U x-∑ x,R.baseTerm c p V x| ≤ (n.val:ℝ)^4*6*(θ*ε*(c.direct+C^2/σ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => b1 x).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cf]
  have s2 : |∑ x,(PathData.atomSeries R.cubic p U x+PathData.atomSeries R.quartic p U x)-
      ∑ x,(PathData.atomSeries R.cubic p V x+PathData.atomSeries R.quartic p V x)| ≤ (n.val:ℝ)^4*(θ*ε*(2*C/σ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => θ*ε*(2*C/σ)) fun x _ => ?_).trans_eq ?_)
    · rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (b2 x) (b3 x)).trans ?_)
      have e : 0 ≤ ε*(C/σ) := mul_nonneg h.pos (div_nonneg hC hσ.le)
      have e2 := mul_le_mul_of_nonneg_right hθ2 e
      have e3 := mul_le_mul_of_nonneg_right hθ3 e
      calc θ^(3-1)*ε/σ*C+θ^(4-1)*ε/σ*C=θ^2*(ε*(C/σ))+θ^3*(ε*(C/σ)) := by norm_num; ring
        _ ≤ θ*(ε*(C/σ))+θ*(ε*(C/σ)) := add_le_add e2 e3
        _ = _ := by ring
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cs]
  have s3 : |∑ x,PathData.atomSeries R.loop p U x-∑ x,PathData.atomSeries R.loop p V x| ≤ (n.val:ℝ)^4*(θ*ε*(Λ/σ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => θ*ε*(Λ/σ)) fun x _ => ?_).trans_eq ?_)
    · refine (b4 x).trans_eq ?_; norm_num; ring
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cs]
  unfold PathData.principal
  have e (a b d a' b' d' : ℝ) : β*(a+b)+d-(β*(a'+b')+d')=β*((a-a')+(b-b'))+(d-d') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hβ]
  have t1 := (abs_add_le _ _).trans (add_le_add s1 s2)
  have t2 := mul_le_mul_of_nonneg_left t1 hβ
  refine (add_le_add t2 s3).trans ?_
  have hn : (0:ℝ) ≤ (n.val:ℝ)^4 := by positivity
  have k1 : 0 ≤ (n.val:ℝ)^4*(θ*ε)*(6*(c.direct+C^2/σ)+2*C/σ) := by positivity
  have k2 : 0 ≤ β*((n.val:ℝ)^4*(θ*ε)*(Λ/σ)) := by positivity
  have f : (n.val:ℝ)^4*(β+1)*(θ*ε)*rateOf c σ C Λ=
      β*((n.val:ℝ)^4*6*(θ*ε*(c.direct+C^2/σ))+(n.val:ℝ)^4*(θ*ε*(2*C/σ)))+(n.val:ℝ)^4*(θ*ε*(Λ/σ))+
      (n.val:ℝ)^4*(θ*ε)*(6*(c.direct+C^2/σ)+2*C/σ)+β*((n.val:ℝ)^4*(θ*ε)*(Λ/σ)) := by unfold rateOf; ring
  rw [f]; linarith

theorem channels (hΛ : 0 ≤ Λ) (p : BudgetPoint) (ht : θ ≤ p.threshold) {β : ℝ} (hβ : 0 ≤ β) :
    |R.inChannels c p β U-R.inChannels c p β V| ≤ (n.val:ℝ)^4*(β+1)*(θ*ε)*rateOf c σ C Λ := by
  unfold PathData.inChannels
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul]
  have hc : (0:ℝ)<Fintype.card Signed := by exact_mod_cast Fintype.card_pos
  rw [abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => (h.pull s 0).principal R B hΛ p ht hβ).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end action
end Near
end YM.CF.Toron
end
