import TargetReconstruction.Cone.Var

/-! Continuation in the successive spatial differences of a time-ordered word. -/

namespace TargetReconstruction.Cone
open Paper Function Filter
open scoped Topology
noncomputable section

namespace Step
open Words
variable {n : ℕ} {x : Fin n → Space} {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {G : Points V} {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V}

def Ordered (x : Fin n → Space) := StrictAnti fun i => x i 3

def move (x : Fin n → Space) (j : ℕ) (t : ℝ) (i : Fin n) :=
  if i.val < j then x i else x i + t • axis 0

def Allowed (x : Fin n → Space) (s : Finset ℕ) :=
  ∀ i k : Fin n, i.val + 1 = k.val → k.val ∉ s → x i 0 = x k 0

def Vanishes (o : Ops V) (G : Points V) (D : Module.End ℂ V) (n : ℕ) (s : Finset ℕ) :=
  ∀ x : Fin n → Space, Ordered x → Allowed x s → ∀ u, total o G D x u = 0

theorem propagate {m : ℕ} (hn : n ≤ 2*m+2)
    (base : Vanishes o G D n ∅)
    (add : ∀ j s, (s = ∅ ∨ j ≤ m ∨ n - j ≤ m) →
      Vanishes o G D n s → Vanishes o G D n (insert j s)) :
    ∀ x : Fin n → Space, Ordered x → ∀ u, total o G D x u = 0 := by
  have go (s : Finset ℕ) (hs : m+1 ∉ s) : Vanishes o G D n (insert (m+1) s) := by
    induction s using Finset.induction_on with
    | empty => exact add _ _ (.inl rfl) base
    | @insert j s _ ih =>
      simp only [Finset.mem_insert, not_or] at hs
      rw [Finset.insert_comm]
      exact add _ _ (by omega) (ih hs.2)
  intro x hx
  apply go ((Finset.range n).erase (m+1)) (Finset.notMem_erase _ _) x hx
  intro i k _ hk
  exact False.elim (hk (by by_cases e : k.val = m+1 <;> simp [e, k.isLt]))

theorem start (hx : Ordered x) : Injective x :=
  fun _ _ e => StrictAnti.injective hx (congrArg (fun y : Space => y 3) e)

theorem orderedMove (hx : Ordered x) (j : ℕ) (t : ℝ) : Ordered (move x j t) := by
  have e (i : Fin n) : move x j t i 3 = x i 3 := by
    unfold move
    split <;> simp [axis]
  intro i k h
  simp only [e]
  exact hx h

@[simp] theorem moveZero (x : Fin n → Space) (j : ℕ) : move x j 0 = x := by
  funext i
  simp [move]

theorem moveAdd (x : Fin n → Space) (j : ℕ) (t s : ℝ) :
    move (move x j t) j s = move x j (t+s) := by
  funext i
  by_cases h : i.val < j <;> simp [move,h,add_smul,add_assoc]

theorem flat (hs : Allowed x ∅) : ∃ c, ∀ i, x i 0 = c := by
  cases n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n =>
    refine ⟨x 0 0,fun i => ?_⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hs i.castSucc i.succ rfl (by simp)).symm.trans ih

theorem reduce {j : ℕ} {s : Finset ℕ} (hx : Ordered x) (hs : Allowed x (insert j s))
    (hj : 0 < j) (hn : j < n) : ∃ y t, Ordered y ∧ Allowed y s ∧ move y j t = x := by
  let a : Fin n := ⟨j-1,by omega⟩
  let b : Fin n := ⟨j,hn⟩
  let r := x a 0 - x b 0
  refine ⟨move x j r,-r,orderedMove hx _ _,?_,by rw [moveAdd,add_neg_cancel,moveZero]⟩
  intro i k h hk
  rcases lt_trichotomy k.val j with hl|he|hr
  · simpa [move,hl,show i.val < j by omega] using hs i k h (by simp [hl.ne,hk])
  · have ei : i = a := Fin.ext (by dsimp [a]; omega)
    have ek : k = b := Fin.ext he
    rw [ei,ek]
    simp [move, r, a, b, show j-1 < j by omega,axis]
  · simp [move,not_lt.mpr hr.le,show ¬ i.val < j by omega,hs i k h (by simp [hr.ne',hk])]

open Flux (hit)

def tailSet (n j : ℕ) := Finset.univ.filter fun i : Fin n => j ≤ i.val

def changeLabel (d : Fin 4 → Module.End ℂ V) (u : Fin n → V) (i : Fin n) :=
  update u i (d 0 (u i))

/-- The velocity of a suffix translation is the sum of the individual point velocities. -/
theorem pointsDeriv (E : RightAngles o G) (hd : Derives G d) (hx : Ordered x)
    (j : ℕ) (u : Fin n → V) :
    HasDerivAt (fun t => G n (move x j t) u)
      (∑ i ∈ tailSet n j, G n x (changeLabel d u i)) 0 := by
  let A (i : Fin n) : Fin n → Space := Pi.single i (axis 0)
  let f := fun p => G n p u
  let L := fderiv ℝ f x
  have df : HasFDerivAt f L x :=
    (((E.smooth n u).contDiffAt (openInj (start hx))).differentiableAt (by simp)).hasFDerivAt
  have along (a : Fin n → Space) : HasDerivAt (fun t : ℝ => f (x + t • a)) (L a) 0 :=
    df.comp_hasDerivAt_of_eq 0 (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x) (by simp)
  have part (i : Fin n) : L (A i) = G n x (changeLabel d u i) := by
    have p := hd 0 (u i) n i u x (start hx)
    rw [update_eq_self] at p
    have e (t : ℝ) : update x i (x i + t • axis 0) = x + t • A i := by
      funext k
      by_cases h : k = i
      · subst k; simp [A]
      · simp [A,h]
    simp only [e] at p
    exact (along (A i)).unique p
  have e (t : ℝ) : move x j t = x + t • ∑ i ∈ tailSet n j, A i := by
    funext k
    by_cases hk : k.val < j
    · simp [move,A,Finset.sum_apply,Pi.single_apply,tailSet,hk,not_le.mpr hk]
    · simp [move,A,Finset.sum_apply,Pi.single_apply,tailSet,hk,le_of_not_gt hk]
  simp only [e]
  simpa only [map_sum, part] using along (∑ i ∈ tailSet n j, A i)

theorem hitDeriv (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D)
    (hx : Ordered x) (u : Fin n → V) (i k : Fin n) :
    G n x (changeLabel d (hit o D k u) i) = G n x (hit o D k (changeLabel d u i)) := by
  symm
  apply eqG (start hx)
  intro p
  by_cases h : p = i
  · subst p
    simp only [changeLabel,hit,update_self]
    split
    · exact Variation.dPar E hd _ _
    · split
      · exact L.comm _ _
      · exact Same.refl _
  · simp only [changeLabel,hit,update_of_ne h]
    exact Same.refl _

theorem totalDeriv (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D)
    (hx : Ordered x) (j : ℕ) (u : Fin n → V) (t : ℝ) :
    HasDerivAt (fun s => total o G D (move x j s) u)
      (∑ i ∈ tailSet n j, total o G D (move x j t) (changeLabel d u i)) t := by
  have h := orderedMove hx j t
  unfold total
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro k _
  have p := pointsDeriv E hd h j (hit o D k u)
  simp only [hitDeriv E hd L h,moveAdd] at p
  rw [hasDerivAt_iff_tendsto_slope_zero] at p ⊢
  simpa only [zero_add,add_zero] using p

/-- All derivatives vanish at the initial cut because the initial identity holds for every label. -/
theorem line {j : ℕ} (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D)
    (hx : Ordered x) (ha : ∀ u, AnalyticOnNhd ℝ (fun t => total o G D (move x j t) u) Set.univ)
    (hz : ∀ u, total o G D x u = 0) (t : ℝ) (u : Fin n → V) :
    total o G D (move x j t) u = 0 := by
  let f (v : Fin n → V) (s : ℝ) := total o G D (move x j s) v
  have jet (r : ℕ) (v : Fin n → V) : iteratedDeriv r (f v) 0 = 0 := by
    induction r generalizing v with
    | zero => simp [f,hz]
    | succ r ih =>
      have e : deriv (f v) = fun s => ∑ i ∈ tailSet n j, f (changeLabel d v i) s :=
        funext fun s => (totalDeriv E hd L hx j v s).deriv
      rw [iteratedDeriv_succ',e,iteratedDeriv_fun_sum (fun i _ => (ha (changeLabel d v i) 0 trivial).contDiffAt)]
      exact Finset.sum_eq_zero fun i _ => ih _
  have top : analyticOrderAt (f u) 0 = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun _ =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha u 0 trivial)).mpr fun r _ => jet r u
  exact (ha u).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) (analyticOrderAt_eq_top.mp top) (Set.mem_univ t)

variable {k l m : ℕ}

omit [AddCommGroup V] [Module ℂ V] in
theorem ready (u : Fin n → V) (hx : Ordered x) (neg : ∀ i, x i 3 < 0) :
    Ready (pack u x) := by
  refine ⟨?_,?_,List.pairwise_ofFn.mpr fun _ _ h => (hx h).le⟩
  · simpa [Apart,places,pack,List.map_ofFn,comp_def,List.nodup_ofFn] using start hx
  · intro e he
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp he
    exact neg i

omit [AddCommGroup V] [Module ℂ V] in
theorem join (u : Fin k → V) (p : Fin k → Space) (v : Fin l → V) (q : Fin l → Space) :
    pack u p ++ pack v q = pack (Fin.append u v) (Fin.append p q) := by
  rw [pack, pack, ← List.ofFn_fin_append, pack]
  congr 1
  funext i
  exact Fin.addCases (fun i => by simp) (fun j => by simp) i

/-- Translate time to the gap and reflect the first cluster twice, using null labels. -/
theorem asCorr (E : RightAngles o G) {z : Fin (k+l) → Space} (hz : Ordered z)
    (u : Fin (k+l) → V) (a : Space) (t : ℝ) :
    G (k+l) (move z k t) u =
      corr G (refl o (refl o (pack (fun i : Fin k => u (i.castAdd l)) (fun i : Fin k => z (i.castAdd l) + a))) ++
        shift (t • axis 0) (pack (fun i : Fin l => u (i.natAdd k)) (fun i => z (i.natAdd k) + a))) := by
  let p (i : Fin k) := z (i.castAdd l) + a
  let q (i : Fin l) := z (i.natAdd k) + a
  have e : Fin.append p (fun i => q i + t • axis 0) = fun i => move z k t i + a := by
    funext i
    refine Fin.addCases (fun r => ?_) (fun s => ?_) i
    · simp [p,move]
    · simp [q,move,add_right_comm]
  have h := start (orderedMove hz k t)
  rw [← E.translation _ a _ _ h,reflPack,reflPack]
  have sh (v : Fin l → V) : shift (t • axis 0) (pack v q) = pack v (fun i => q i + t • axis 0) := by
    simp only [shift, pack, List.map_ofFn, comp_def]
  rw [sh,join,corrPack]
  unfold mirror
  simp only [Fin.rev_rev,flip2]
  rw [e]
  symm
  apply eqG (fun _ _ he => h (add_right_cancel he))
  intro i
  refine Fin.addCases (fun r => ?_) (fun s => ?_) i
  · rw [Fin.append_left]
    exact E.star_star _
  · rw [Fin.append_right]
    exact Same.refl _

theorem gap {z : Fin (k+l) → Space} (hz : Ordered z) (hk : 0 < k) (hl : k < k+l) :
    ∃ a : Space, a 0 = 0 ∧ (∀ i : Fin k, 0 < (z (i.castAdd l) + a) 3) ∧
      (∀ i : Fin l, (z (i.natAdd k) + a) 3 < 0) := by
  let r : Fin (k+l) := ⟨k-1,by omega⟩
  let s : Fin (k+l) := ⟨k,hl⟩
  obtain ⟨c,hs,hr⟩ := exists_between (hz (show r < s by simp [r,s]; omega))
  refine ⟨(-c) • axis 3,by simp [axis],fun i => ?_,fun i => ?_⟩
  · have h := hr.trans_le (StrictAnti.antitone hz (show i.castAdd l ≤ r by change i.val ≤ k-1; omega))
    simpa [axis,← sub_eq_add_neg] using sub_pos.mpr h
  · have h := lt_of_le_of_lt (StrictAnti.antitone hz (show s ≤ i.natAdd k by change k ≤ k+i.val; omega)) hs
    simpa [axis,← sub_eq_add_neg] using sub_neg.mpr h

theorem analyticPoint {z : Fin (k+l) → Space} (E : RightAngles o G)
    (A : ∀ c, AnalyticOn o G (Flat 0 c)) (B : AnalyticOn o G (Short m))
    (hz : Ordered z) (hk : 0 < k) (hl : k < k+l)
    (small : (∃ c, ∀ i, z i 0 = c) ∨ k ≤ m ∨ k+l-k ≤ m) (u : Fin (k+l) → V) :
    AnalyticOnNhd ℝ (fun t => G (k+l) (move z k t) u) Set.univ := by
  obtain ⟨a,ha,hp,hq⟩ := gap hz hk hl
  let p (i : Fin k) := z (i.castAdd l) + a
  let q (i : Fin l) := z (i.natAdd k) + a
  let v (i : Fin k) := u (i.castAdd l)
  let w (i : Fin l) := u (i.natAdd k)
  have hp' : Ready (refl o (pack v p)) := by
    rw [reflPack]
    apply ready
    · intro i j h
      simp only [mirror,flip_coord,if_true,p,PiLp.add_apply,neg_lt_neg_iff,add_lt_add_iff_right]
      exact hz (show j.rev.castAdd l < i.rev.castAdd l from Fin.rev_lt_rev.mpr h)
    · intro i
      simp only [mirror,flip_coord,if_true,neg_lt_zero]
      exact hp i.rev
  have hq' : Ready (pack w q) := by
    refine ready _ (fun i j h => ?_) hq
    simp only [q,PiLp.add_apply,add_lt_add_iff_right]
    exact hz (show i.natAdd k < j.natAdd k by change k+i.val < k+j.val; omega)
  simp only [asCorr E hz u a]
  rcases small with ⟨c,hc⟩ | h
  · refine A c _ _ hp' hq' ?_ 0 (by decide)
    right
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp he
    simp [q,ha,hc]
  · refine B _ _ hp' hq' ?_ 0 (by decide)
    simp only [Short,Set.mem_setOf_eq,places,List.length_map,refl,List.length_reverse,pack,List.length_ofFn]
    omega

theorem analytic {j : ℕ} (E : RightAngles o G)
    (A : ∀ c, AnalyticOn o G (Flat 0 c)) (B : AnalyticOn o G (Short m))
    (hx : Ordered x) (hj : 0 < j) (hn : j < n)
    (small : (∃ c, ∀ i, x i 0 = c) ∨ j ≤ m ∨ n-j ≤ m) (u : Fin n → V) :
    AnalyticOnNhd ℝ (fun t => total o G D (move x j t) u) Set.univ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => analyticPoint E A B hx hj hn small (hit o D i u)

theorem compose
    {δ : Fin 2 → Module.End ℂ V} (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D)
    (hD : IsVar o δ D) (F : ∀ c w, Apart w → places w ∈ Flat 0 c → Ward o G δ w)
    (A : ∀ c, AnalyticOn o G (Flat 0 c)) {m : ℕ} (B : AnalyticOn o G (Short m)) (hn : n ≤ 2*m+2) :
    ∀ x : Fin n → Space, Ordered x → ∀ u, total o G D x u = 0 := by
  apply propagate hn
  · intro x hx hs u
    obtain ⟨c,hc⟩ := flat hs
    rw [← wardPack]
    refine F c _ ?_ ?_ D hD
    · simpa [Apart, places, pack, List.map_ofFn, comp_def, List.nodup_ofFn] using start hx
    · intro y hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp he
      exact hc i
  · intro j s hj ih x hx hs
    by_cases valid : 0 < j ∧ j < n
    · obtain ⟨y,t,hy,hs',rfl⟩ := reduce hx hs valid.1 valid.2
      exact line E hd L hy (analytic E A B hy valid.1 valid.2
        (by rcases hj with rfl|h <;> [exact .inl (flat hs'); exact .inr h])) (ih y hy hs') t
    · apply ih x hx
      exact fun i k h hk => hs i k h (by rw [Finset.mem_insert]; exact not_or.mpr ⟨by omega,hk⟩)

end Step

/-- The Ward identity extends from flat words to all strictly time-ordered words of length at most 2m+2. -/
theorem stepNode : StepNode := by
  intro V _ _ o G d δ E hd L F A m B w hn hw D hD
  have e := Step.compose E hd (L D hD) hD F A B hn (fun i => (w.get i).2)
    (fun i j hij => List.pairwise_iff_get.mp hw i j hij) (fun i => (w.get i).1)
  rw [← Words.wardPack, Words.unpack] at e
  exact e
end
end TargetReconstruction.Cone
