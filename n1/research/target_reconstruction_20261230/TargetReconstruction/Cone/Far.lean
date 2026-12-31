import TargetReconstruction.Cone.Points
import TargetReconstruction.Cone.WordsStats
import TargetReconstruction.Cone.Turn

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Far
open Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k l : ℕ} {D : Type}

def Uniform (G : Points V) (x : D → Fin k → Space) :=
  ∀ u, ∃ C : ℝ, ∀ d, ‖G k (x d) u‖ ≤ C

lemma exchange (h : RightAngles o G) (σ : Equiv.Perm (Fin k))
    (x : D → Fin k → Space) (hx : ∀ d, Injective (x d))
    (u : Uniform G fun d => x d ∘ σ) : Uniform G x := by
  revert x
  cases k with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact fun _ _ h => h
  | succ k =>
    have H : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction H using Submonoid.closure_induction with
    | one => exact fun _ _ h => h
    | mul a b _ _ ha hb => exact fun x hx u => ha x hx (hb _ (fun d => (hx d).comp a.injective) u)
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      intro x hx H v
      let j := i.castSucc
      have part (b : Bool) (z : V) (hz : Words.grade o b z) :
          ∃ C : ℝ, ∀ d, ‖G _ (x d) (update v j z)‖ ≤ C := by
        let w := update v j z
        obtain ⟨C,hC⟩ := H (update w i.succ (twist o b (w i.succ)) ∘ Equiv.swap j i.succ)
        refine ⟨C,fun d => ?_⟩
        rw [cross h (hx d) (i := j) (j := i.succ) rfl w b (by simpa [w] using hz)]
        exact hC d
      obtain ⟨C,hC⟩ := part false (v j + o.par (v j)) (by simp [Words.grade,twice,add_comm])
      obtain ⟨B,hB⟩ := part true (v j - o.par (v j)) (by simp [Words.grade,twice])
      refine ⟨(C+B)/2, fun d => ?_⟩
      have e := (norm_add_le _ _).trans (add_le_add (hC d) (hB d))
      rw [MultilinearMap.map_update_add,MultilinearMap.map_update_sub,update_eq_self,
        add_add_sub_cancel,← two_mul,norm_mul,Complex.norm_ofNat] at e
      linarith

lemma casesFinite {ι : Type} [Finite ι] (p : ι → D → Prop) (hp : ∀ d, ∃ i, p i d)
    (x : D → Fin k → Space)
    (H : ∀ i, Uniform G fun d : {d // p i d} => x d.val) : Uniform G x := by
  intro u
  choose C hC using fun i => H i u
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,fun d => ?_⟩
  obtain ⟨i,hi⟩ := hp d
  exact (hC i ⟨d,hi⟩).trans (hB (Set.mem_range_self i))

lemma joined {A B : Type} (f : A → B) (x : Fin k → A) (y : Fin l → A) :
    (fun i => f (Fin.append x y i)) = Fin.append (fun i => f (x i)) (fun j => f (y j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

omit [AddCommGroup V] [Module ℂ V] in
lemma packs (u : Fin k → V) (x : Fin k → Space) (v : Fin l → V) (y : Fin l → Space) :
    pack u x ++ pack v y = pack (Fin.append u v) (Fin.append x y) := by
  unfold pack
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma separate {x : Fin k → Space} {y : Fin l → Space} (hx : Injective x) (hy : Injective y)
    (hp : ∀ i j, y j 3 < x i 3) : Injective (Fin.append x y) := by
  intro i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> simp only [Fin.append_left,Fin.append_right]
  · exact fun e => congrArg _ (hx e)
  · intro e; exact ((hp a b).ne (congrArg (fun z : Space => z 3) e.symm)).elim
  · intro e; exact ((hp b a).ne (congrArg (fun z : Space => z 3) e)).elim
  · exact fun e => congrArg _ (hy e)

def negTimes (x : Fin k → Space) := Injective x ∧ ∀ i, x i 3 < 0

omit [AddCommGroup V] [Module ℂ V] in
lemma ready {x : Fin k → Space} (u : Fin k → V) (hx : negTimes x)
    (hm : Antitone fun i => x i 3) : Ready (pack u x) := by
  refine ⟨by simpa [Apart,places,pack,List.map_ofFn,comp_def,List.nodup_ofFn] using hx.1, ?_,
    List.pairwise_ofFn.mpr fun _ _ hij => hm hij.le⟩
  intro e he
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp he
  exact hx.2 i

lemma diagonal (h : RightAngles o G) (u : Fin k → V) {K : Set (Fin k → Space)}
    (hc : IsCompact K) (hn : ∀ x ∈ K, negTimes x) :
    ∃ C, ∀ x ∈ K, (corr G (refl o (pack u x) ++ pack u x)).re ≤ C := by
  let F (x : Fin k → Space) := Fin.append (mirror flip x) x
  have cf : Continuous F := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F,Fin.append_left]; exact (continuous_apply j).comp flipCont
    · simp only [F,Fin.append_right]; fun_prop
  have hf (x) (hx : x ∈ K) : Injective (F x) := by
    obtain ⟨hi,hx⟩ := hn x hx
    refine separate (flipInj hi) hi fun i j => ?_
    simp only [mirror,flip_coord,if_true]
    linarith [hx i.rev,hx j]
  simp only [reflPack,packs,corrPack]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := fun x =>
    G _ (F x) (Fin.append (mirror o.star u) u))
    (fun x hx => ((cont h (hf x hx) _).comp cf.continuousAt).continuousWithinAt)
  exact ⟨C,fun x hx => (re_le_norm _).trans (hC x hx)⟩

lemma spatial (h : RightAngles o G) {x : Fin k → Space} (u : Fin k → V)
    (hx : negTimes x) {a : Space} (ha : a 3 = 0) :
    corr G (refl o (pack u (fun i => x i + a)) ++ pack u (fun i => x i + a)) =
    corr G (refl o (pack u x) ++ pack u x) := by
  have hf : mirror flip (fun i => x i + a) = fun i => mirror flip x i + a := by
    funext i
    simp only [mirror,flip,PiLp.add_apply,ha,add_zero]
    abel
  simp only [reflPack,packs,corrPack,hf,← joined (fun p : Space => p + a)]
  apply h.translation
  refine separate (flipInj hx.1) hx.1 fun i j => ?_
  simp only [mirror,flip_coord,if_true]
  linarith [hx.2 i.rev,hx.2 j]

def posTimes (x : Fin k → Space) := Injective x ∧ ∀ i, 0 < x i 3

lemma shifted {y : Fin l → Space} (hy : negTimes y) {a : Space} (ha : a 3 ≤ 0) :
    negTimes fun i => y i + a :=
  ⟨fun _ _ e => hy.1 (add_right_cancel e), fun i => add_neg_of_neg_of_nonpos (hy.2 i) ha⟩

lemma paired (h : RightAngles o G) {x : Fin k → Space} {y : Fin l → Space}
    (hx : posTimes x) (hy : negTimes y)
    (u : Fin k → V) (v : Fin l → V) :
    G _ (Fin.append x y) (Fin.append u v) =
      corr G (refl o (pack (mirror o.star u) (mirror flip x)) ++ pack v y) := by
  have hf : mirror flip (mirror flip x) = x := by funext i; simp [mirror]
  rw [reflPack,hf,packs,corrPack]
  symm
  apply PointLimit.null_congr _ (separate hx.1 hy.1 fun i j => (hy.2 j).trans (hx.2 i))
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left,mirror,Fin.rev_rev]; exact h.star_star _
  · simp only [Fin.append_right,sub_self]
    intro n i w z _
    exact MultilinearMap.map_coord_zero _ i (by simp)

lemma estimate (h : RightAngles o G) {x : Fin k → Space} {y : Fin l → Space}
    (hx : posTimes x) (hy : negTimes y)
    (mx : Antitone fun i => x i 3) (my : Antitone fun i => y i 3)
    (u : Fin k → V) (v : Fin l → V) {a : Space} (ha : a 3 ≤ 0) :
    ‖G _ (Fin.append x fun i => y i + a) (Fin.append u v)‖ ≤
      (corr G (refl o (pack (mirror o.star u) (mirror flip x)) ++ pack (mirror o.star u) (mirror flip x))).re +
      (corr G (refl o (pack v y) ++ pack v y)).re := by
  let b := a - a 3 • axis 3
  have hb : b 3 = 0 := by simp [b,axis]
  have hr := ready v (shifted hy hb.le) (fun i j hij => add_le_add_left (my hij) _)
  have e : pack v (fun i => y i + a) = PointLimit.back (-(a 3)) (pack v fun i => y i + b) := by
    simp only [PointLimit.back,shift,pack,List.map_ofFn,comp_def,neg_smul,neg_neg]
    simp [b,add_assoc]
  rw [paired h hx (shifted hy ha),e]
  refine (PointLimit.bound h (ready _ ⟨flipInj hx.1,?_⟩ ?_) (PointLimit.back_ready hr (neg_nonneg.mpr ha))).trans ?_
  · intro i; simpa [mirror,flip_coord] using hx.2 i.rev
  · intro i j hij
    simp only [mirror,flip_coord,if_true,neg_le_neg_iff]
    exact mx (Fin.rev_le_rev.mpr hij)
  · rw [← spatial h v hy hb]
    exact add_le_add le_rfl (PointLimit.diag h hr (neg_nonneg.mpr ha))

lemma halfspaces (h : RightAngles o G) {K : Set (Fin k → Space)} {L : Set (Fin l → Space)}
    (hc : IsCompact K) (hd : IsCompact L) (hn : ∀ x ∈ K, posTimes x) (hm : ∀ y ∈ L, negTimes y)
    (x : D → Fin k → Space) (y : D → Fin l → Space) (a : D → Space)
    (hx : ∀ d, x d ∈ K) (hy : ∀ d, y d ∈ L) (ha : ∀ d, a d 3 ≤ 0) :
    Uniform G fun d => Fin.append (x d) (fun i => y d i + a d) := by
  let P (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) (d : D) :=
    Antitone (fun i => x d (p.1 i) 3) ∧ Antitone (fun i => y d (p.2 i) 3)
  have s {n : ℕ} (f : Fin n → ℝ) : Antitone fun i => f (Tuple.sort (-f) i) :=
    fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort (-f) hij)
  apply casesFinite P (fun d => ⟨(_, _),s (fun i => x d i 3),s (fun i => y d i 3)⟩)
  rintro ⟨p,q⟩
  let σ := finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr p q).trans finSumFinEquiv)
  apply exchange h σ
  · intro d
    obtain ⟨hi,hj⟩ := hn _ (hx d.val)
    obtain ⟨hi',hj'⟩ := shifted (hm _ (hy d.val)) (ha d.val)
    exact separate hi hi' fun i j => (hj' j).trans (hj i)
  intro u
  let v (i : Fin k) := u (i.castAdd l)
  let w (j : Fin l) := u (j.natAdd k)
  have np (z) (hz : z ∈ K) : posTimes (z ∘ p) :=
    ⟨(hn z hz).1.comp p.injective, fun i => (hn z hz).2 _⟩
  have nq (z) (hz : z ∈ L) : negTimes (z ∘ q) :=
    ⟨(hm z hz).1.comp q.injective, fun i => (hm z hz).2 _⟩
  obtain ⟨C,hC⟩ := diagonal h (mirror o.star v)
    (hc.image (f := fun z => mirror flip (z ∘ p)) (flipCont.comp (by unfold Function.comp; fun_prop)))
    (by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨flipInj (np z hz).1,fun i => ?_⟩
      simpa [mirror,flip_coord] using (np z hz).2 i.rev)
  obtain ⟨B,hB⟩ := diagonal h w (hd.image (f := fun z => z ∘ q) (by unfold Function.comp; fun_prop))
    (by rintro _ ⟨z,hz,rfl⟩; exact nq z hz)
  refine ⟨C+B,fun d => ?_⟩
  have e : Fin.append (x d.val) (fun i => y d.val i + a d.val) ∘ σ =
      Fin.append (x d.val ∘ p) (fun i => (y d.val ∘ q) i + a d.val) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [σ]
  dsimp only
  rw [e,show u = Fin.append v w from Fin.append_castAdd_natAdd.symm]
  exact (estimate h (np _ (hx d.val)) (nq _ (hy d.val)) d.property.1 d.property.2 v w (ha d.val)).trans
    (add_le_add (hC _ ⟨_,hx d.val,rfl⟩) (hB _ ⟨_,hy d.val,rfl⟩))

open Turn
def opposite (F : Frame) : Frame where
  p := F.p
  s := fun i => -F.s i
  sign i := by rcases F.sign i with h|h <;> simp [h]
  B := -F.B
  unitary := by simpa [mem_unitaryGroup_iff] using F.unitary
  quat x := by
    have e : (WithLp.toLp 2 fun i => -F.s i * x (F.p i) : Space) = -F.act x := by
      ext i; simp [Frame.act]
    have q (x : Space) : quaternion (-x) = -quaternion x := by
      simp [quaternion,Finset.sum_neg_distrib]; abel
    rw [e,q,show quaternion (F.act x) = _ from F.quat x]
    simp

lemma axisChoice : ∃ F : Fin 4 × Bool → Frame, ∀ a : Space, ∃ i, (F i).act a 3 ≤ -(‖a‖/2) := by
  choose F hf using exists_frame
  refine ⟨fun p => if p.2 then opposite (F p.1) else F p.1,fun a => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, ‖a‖/2 ≤ |a i| := by
    by_contra! h
    have e : ∑ i, ‖a i‖ ^ 2 < ∑ _ : Fin 4, (‖a‖/2)^2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        pow_lt_pow_left₀ (by simpa using h i) (norm_nonneg _) (by decide)
    rw [← EuclideanSpace.norm_sq_eq] at e
    simp at e
    nlinarith
  have eq : |(F i).act a 3| = |a i| := by
    rcases (F i).sign 3 with e|e <;> simp [Frame.act,hf,e]
  rw [← eq,le_abs] at hi
  rcases hi with h|h
  · refine ⟨(i,true),?_⟩
    simpa [opposite,Frame.act] using h
  · exact ⟨(i,false),by dsimp; linarith⟩

lemma rotate (h : RightAngles o G) (F : Frame) {R : ℝ}
    {K : Set (Fin k → Space)} {L : Set (Fin l → Space)}
    (hc : IsCompact K) (hd : IsCompact L) (hn : ∀ x ∈ K, Injective x) (hm : ∀ y ∈ L, Injective y)
    (br : ∀ x ∈ K, ‖x‖ < R) (bs : ∀ y ∈ L, ‖y‖ < R)
    (x : D → Fin k → Space) (y : D → Fin l → Space) (a : D → Space)
    (hx : ∀ d, x d ∈ K) (hy : ∀ d, y d ∈ L) (ha : ∀ d, F.act (a d) 3 ≤ -(2*R)) :
    Uniform G fun d => Fin.append (x d) (fun i => y d i + a d) := by
  let b := R • axis 3
  let X (z : Fin k → Space) (i : Fin k) := F.act (z i) + b
  let Y (z : Fin l → Space) (i : Fin l) := F.act (z i) - b
  let A (d : D) := F.act (a d) + b + b
  have cf : Continuous F.act := by unfold Frame.act; fun_prop
  have bt : b 3 = R := by simp [b,axis]
  have aux {n : ℕ} (z : Fin n → Space) (i : Fin n) : |F.act (z i) 3| ≤ ‖z‖ := by
    have h := (PiLp.norm_apply_le (z i) (F.p 3)).trans (norm_le_pi_norm z i)
    rcases F.sign 3 with e|e <;> simpa [Frame.act,e] using h
  have px : ∀ z ∈ X '' K, posTimes z := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨fun _ _ e => hn z hz (F.injective (add_right_cancel e)),fun i => ?_⟩
    simp only [X,PiLp.add_apply,bt]
    linarith [(abs_le.mp (aux z i)).1,br _ hz]
  have ny : ∀ z ∈ Y '' L, negTimes z := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨fun _ _ e => hm z hz (F.injective (sub_left_inj.mp e)),fun i => ?_⟩
    simp only [Y,PiLp.sub_apply,bt]
    linarith [(abs_le.mp (aux z i)).2,bs _ hz]
  have na (d) : A d 3 ≤ 0 := by simp only [A,PiLp.add_apply,bt]; linarith [ha d]
  have H := halfspaces h (hc.image (show Continuous X by unfold X; fun_prop))
    (hd.image (show Continuous Y by unfold Y; fun_prop)) px ny (X ∘ x) (Y ∘ y) A
    (fun d => ⟨_,hx d,rfl⟩) (fun d => ⟨_,hy d,rfl⟩) na
  intro u
  obtain ⟨C,hC⟩ := H (fun i => o.rot (1,F.B) (u i))
  refine ⟨C,fun d => ?_⟩
  let z := Fin.append (x d) (fun i => y d i + a d)
  have e : (fun i => F.act (z i) + b) =
      Fin.append (X (x d)) (fun i => Y (y d) i + A d) := by
    unfold z
    rw [joined (fun p => F.act p + b)]
    congr 1
    funext i
    have add (v w) : F.act (v+w) = F.act v + F.act w := by ext; simp [Frame.act,mul_add]
    unfold Y A
    rw [add]; abel
  have hi : Injective (fun i => F.act (z i) + b) := by
    rw [e]
    obtain ⟨i,p⟩ := px _ ⟨_, hx d,rfl⟩
    obtain ⟨j,n⟩ := shifted (ny _ ⟨_,hy d,rfl⟩) (na d)
    exact separate i j fun r s => (n s).trans (p r)
  have hz : Injective z := fun i j ij => hi (by dsimp only; rw [ij])
  change ‖G _ z u‖ ≤ _
  rw [← h.rotation _ _ _ F.right _ (fun i => F.act (z i)) hz (fun i => F.acts _),
    ← h.translation _ b (fun i => F.act (z i)) _ (F.injective.comp hz),e]
  exact hC d

end Far

open Far in
/-- N2. Rotate a large displacement into the past and bound the two sorted words separately. -/
theorem farNode : FarNode := by
  intro V _ _ o G h k l u v K L hc hd hn hm
  obtain ⟨r,hr⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨s,hs⟩ := hd.exists_bound_of_continuousOn continuousOn_id
  let R := max r s + 1
  let D := {p : (Fin k → Space) × (Fin l → Space) × Space // p.1 ∈ K ∧ p.2.1 ∈ L ∧ 4*R ≤ ‖p.2.2‖}
  obtain ⟨F,hF⟩ := axisChoice
  have H : Uniform G (fun d : D => Fin.append d.val.1 fun i => d.val.2.1 i + d.val.2.2) := by
    apply casesFinite (fun i (d : D) => (F i).act d.val.2.2 3 ≤ -(2*R))
    · intro d
      obtain ⟨i,hi⟩ := hF d.val.2.2
      exact ⟨i,by linarith [d.property.2.2]⟩
    intro i
    exact Far.rotate (D := {d : D // (F i).act d.val.2.2 3 ≤ -(2*R)}) (R := R) h (F i) hc hd hn hm
      (fun x hx => lt_of_le_of_lt (hr x hx) (by unfold R; linarith [le_max_left r s]))
      (fun y hy => lt_of_le_of_lt (hs y hy) (by unfold R; linarith [le_max_right r s]))
      (fun d => d.val.val.1) (fun d => d.val.val.2.1) (fun d => d.val.val.2.2)
      (fun d => d.val.property.1) (fun d => d.val.property.2.1) (fun d => d.property)
  obtain ⟨C,hC⟩ := H (Fin.append u v)
  exact ⟨C,4*R,fun x hx y hy a ha => hC ⟨(x,y,a),hx,hy,ha⟩⟩

end
end TargetReconstruction.Cone
