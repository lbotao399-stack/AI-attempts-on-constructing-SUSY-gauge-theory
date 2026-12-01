/-
SPDX-License-Identifier: Apache-2.0
Derived from the Wilson Yang–Mills source distribution, 28 October 2026,
YM/Next/STATIONARY/Lift/{ManyLegs,Pathways}.lean in committee revision
b379615f559643d30b49fb2e05e1efb83d755fc8. Changes by OpenAI Codex,
25 November 2026: expose exact widths in the independent and dependent
cochain lifts and in the final real-color Laurent coefficient estimate.
The source license is reproduced in LICENSE-October.txt.
-/
import YM.Next.STATIONARY.Lift.Pathways

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Lattice RG Exterior Bloch Laurent Filter Finset Asymptotics Stationary
open Matrix (transpose mulVec)
open scoped Matrix Topology ContDiff BigOperators

section independent
variable {t n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
private def recede (m : Keys (n+1) ↪ α) : Keys n ↪ α where
    toFun p := m (p.1.succ,p.2)
    inj' p q h := by have hh := m.injective h; simpa only [Prod.mk.injEq, Fin.succ_inj,Prod.ext_iff] using hh

omit [Fintype α] [DecidableEq α] in
private lemma recedes (m : Keys (t+1) ↪ α) : Uniforms _ _ ((stick t).trans m)
    (fun p : Corn α => locus (recede m) (axes p)) := by
  intro p q H
  have he (i : Fin t) : strands (recede m) (axes p) i=strands (recede m) (axes q) i := by
    funext a
    change (p (m (i.succ,a)):ℂ) = ((q (m (i.succ,a)):ℝ):ℂ); congr 1
    apply H
    rintro ⟨b,hb⟩; have hi : (0,b)=(i.succ,a) := m.injective hb; exact (Fin.succ_ne_zero i) (congr_arg Prod.fst hi).symm
  ext w
  change (∀ i (b : Run t), ∑ j : TypeFace 1, symbol 0 (strands _ (axes p) i) j vac * w (update b i j)=0) ↔
    ∀ i (b : Run t), ∑ j : TypeFace 1, symbol 0 (strands _ (axes q) i) j vac * w (update b i j)=0
  simp_rw [he]

private lemma independent_width (t : ℕ) (σ : ℝ) (hσ : 0 < σ) (m : Keys t ↪ α) :
    ∃ τ K, τ = σ / (4:ℝ)^t ∧ 0 < τ ∧ τ≤σ ∧ 0 ≤ K ∧ ∀ (A : ℝ) (s : ℕ) (f : Run t → Phase α → ℂ), 0 ≤ A →
        (∀ i, Firm σ A (f i)) → (∀ i, Rays s (f i ∘ axes)) →
        (∀ p : Corn α,(fun i => f i (axes p))∈locus m (axes p)) →
        ∃ g : CurRun t → Phase α → ℂ, (∀ i, Firm τ (A*K) (g i)) ∧ (∀ i, Rays (s-t) (g i ∘ axes)) ∧
          ∀ p : Corn α,(fromCurl (strands m (axes p)) (fun i => g i (axes p)))=fun i => f i (axes p) := by
  induction t generalizing σ with
  | zero =>
    refine ⟨σ,1,by simp,hσ,le_rfl,zero_le_one,fun A s f ha hf hw he => ?_⟩
    refine ⟨fun _ => f default,fun _ => by rw [mul_one]; exact hf _,fun _ => hw _,fun p => funext fun i => ?_⟩
    simp [fromCurl,show i=default from Subsingleton.elim ..]
  | succ t ih =>
    obtain ⟨τ,K,hEq,ht,hb,hM,H⟩ := ih (σ/4) (by positivity) (recede m)
    refine ⟨τ,taxWall α σ*K,by rw [hEq, pow_succ, div_div, mul_comm (4:ℝ)],ht,hb.trans (by linarith),mul_nonneg (taxWall_pos hσ).le hM,fun A s f ha hf hj h => ?_⟩
    let F (p : Phase α) (a : TypeFace 1) (x : Run t) := f (Fin.cons a x) p
    let i := (stick t).trans m
    have hx : Cycles (projected i) 1 F := by
      intro p
      funext b x; rw [vac_only b]
      have he : ∑ y : TypeFace 1, symbol 0 (strands _ (axes p) 0) y vac * f (update (Fin.cons (coord 0) x) 0 y) (axes p)=0 := h p 0 _
      simp only [Fin.update_cons_zero] at he; exact he
    have hw : wall (fun p => locus (recede m) (axes p)) F := by
      intro p a j b
      have he : ∑ y : TypeFace 1, symbol 0 (strands m (axes p) j.succ) y vac * f (update (Fin.cons a b) j.succ y) (axes p)=0 := h p _ _
      simp_rw [← Fin.cons_update] at he
      exact he
    obtain ⟨G,hG,Gh,hV,Gp⟩ := wall_lift i hσ ha F (fun i j => hf _) hx (Or.inl (by norm_num))
      (fun i j => hj _) (recedes m) hw
    choose U hU HJ he using fun a => H (A*taxWall α σ) (s-1) (fun b p => G p a b) (mul_nonneg ha (taxWall_pos hσ).le)
      (hG a) (Gh a) (fun p => hV p a)
    let g (b : CurRun (t+1)) : Phase α → ℂ := U (b 0) (Fin.tail b)
    refine ⟨g,fun i => ?_,fun i => ?_,fun p => funext fun b => ?_⟩
    · rw [← mul_assoc]; exact hU _ _
    · rw [show s-(t+1)=s-1-t by omega]; exact HJ _ _
    rw [fromCurl_cons]; simp only [g,Fin.tail_cons,Fin.cons_zero]
    rw [show Fin.tail (strands m (axes p))=strands (recede m) (axes p) from rfl]; simp_rw [he]
    change cob 1 (projected i) G (axes p) (b 0) (Fin.tail b)=_
    rw [← Gp]; simp [F, Fin.cons_self_tail]

end independent

theorem bothleg_width (σ : ℝ) (hs : 0 < σ) : ∃ η K, η = σ/16384 ∧ 0 < η ∧ η≤σ ∧ 0 ≤ K ∧
    ∀ A s (f : Run 2 → Space 1 → ℂ), 0 ≤ A → (∀ i, Firm σ A (f i)) → Contractible (t:=1) f →
      (∀ i, Rays (s+2) (f i ∘ axes)) →
      ∃ g : CurRun 2 → Space 1 → ℂ, (∀ i, Firm η (A*K) (g i)) ∧
        (∀ i, Rays s (g i ∘ axes)) ∧ ∀ (p : Corn (Keys 1)) b,
          fromCurl (plotted (axes p)) (fun i => g i (axes p)) b=f b (axes p) := by
  let τ := endWidth 0 σ
  let w := endWidth 0 τ
  obtain ⟨ht,hT⟩ : 0 < τ ∧ τ ≤ σ := end_paid hs 0
  obtain ⟨hw,hW⟩ : 0 < w ∧ w ≤ τ := end_paid ht 0
  let μ := slim 0 (slim 0 (w/4))
  have hi : 0 < w/4 := by positivity
  have hm : 0 < μ := slim_pos _ (slim_pos _ hi)
  have hl : μ ≤ τ := (slim_le 0 (slim_pos _ hi)).trans ((slim_le _ hi).trans (by linarith))
  let b := payEnd 0 σ
  let c := b * billCon τ 0
  let d := c * payEnd 0 τ
  let e := d * taxWall (Keys 1) w
  let B := b + e * billCon (slim 0 (w/4)) 2
  have hb : 0 ≤ b := payEnd_nonneg hs _
  have hc : 0 ≤ c := mul_nonneg hb (billCon_nonneg ..)
  have hd : 0 ≤ d := mul_nonneg hc (payEnd_nonneg ht _)
  have he : 0 ≤ e := mul_nonneg hd (taxWall_pos hw).le
  have hB : 0 ≤ B := add_nonneg hb (mul_nonneg he (billCon_nonneg ..))
  obtain ⟨u,k,hEq,hk,hΩ,hK,H⟩ := independent_width 1 μ hm (Embedding.refl (Keys 1))
  refine ⟨u,B*k,by rw [hEq]; dsimp [μ,w,τ,endWidth,slim]; ring,hk,hΩ.trans (hl.trans hT),mul_nonneg hB hK,fun A s f ha hh hu hy => ?_⟩
  obtain ⟨X,HX,Hj,Hw,Ht⟩ := open_end (clauses (t:=1) f) hs ha (fun i b => hh _) line_uniform
    (fun i j => ((seal_tail i _).1 (hu.loci.2 i j)).1) hu.loci.1 (Or.inl (by norm_num)) (s:=s+2) (fun i b => hy _)
  have hv : Cycles missing 2 (headPress X) := by
    intro p; rw [← press_cob]
    funext a x; unfold headPress; rw [← Ht]
    exact ((seal_tail p _).1 (hu.loci.2 p a)).2 x
  let T : Corn (Keys 1) → Submodule ℂ (Run 0 → ℂ) := fun p => locus0 (clipVars p)
  have hU : Uniforms (Run 0) _ (stick 0) T := var_uniform fun _ _ he => by unfold T; rw [he]
  have hJ : JetWall (s+2) (headPress X) := press_jet Hj
  obtain ⟨Y,hY,yJ,Hy,Hs⟩ := open_end (headPress X) ht
    (mul_nonneg ha hc) (by unfold c; rw [← mul_assoc]; exact press_cost ht HX) hU (press_wall Hw) hv
    (Or.inl (by norm_num)) hJ
  have h₁ : JetWall (s+1) Y := yJ
  obtain ⟨D,hD,Hd,HD,hp⟩ := press_lift Y hw
    (mul_nonneg ha hd) (by unfold d; rw [← mul_assoc]; exact hY) h₁ Hy (by
      intro p hr
      have hh : p=0 := funext fun ⟨i,k⟩ => by
        rw [show i=0 from @Subsingleton.elim (Fin 1) _ _ _]; exact congr_fun hr k
      subst p; funext i x
      exact (rays_at_zero ((hY i x).analytic_real _)).1 ((h₁ i x).weaker (Nat.succ_le_succ s.zero_le)))
  let V := X-cob 2 missing D
  have Vp p : cob 1 missing V (axes p) = clauses f (axes p) := by unfold V; rw [cob_sub,cob_zero,sub_zero, Ht]
  have hV : CostWall μ (A*B) V := by
    unfold B; rw [mul_add, ← mul_assoc]; exact (HX.mono hm hl le_rfl).sub
      (seal_missing hi (show CostWall (w/4) (A*e) D by unfold e; rw [← mul_assoc]; exact hD))
  have Vj : JetWall (s+1) V := fun i x => (Hj i x).sub (miss_jet Hd i x)
  have Hv : wall locus0 V := by
    intro p a; apply (seal_tail p _).2; refine ⟨(lineTail p).sub_mem (Hw p a) (wall_cob missing HD p a),fun i => ?_⟩
    change headPress V (axes p) a i=0
    rw [show V=X-_ from rfl, press_sub,press_cob]
    simp only [Pi.sub_apply]; apply sub_eq_zero.mpr
    rw [Hs]; unfold cob; rw [hp]
  choose W hZ hq hw' using fun i => H (A*B) (s+1) (fun b p => V p i b) (mul_nonneg ha hB)
    (hV i) (Vj i) (fun p => Hv p i)
  refine ⟨fun b => W (b 0) (Fin.tail b), fun i => ?_,fun i => hq _ _,fun p i => ?_⟩
  · rw [← mul_assoc]; exact hZ _ _
  rw [fromCurl_cons]
  simp only [Fin.cons_zero,Fin.tail_cons,plotted]
  rw [show (fun i => projected (strand i) (axes p)) = strands (Embedding.refl (Keys 1)) (axes p) from rfl]
  simp_rw [hw']; change cob 1 missing V (axes p) _ _=_
  rw [Vp]; simp [clauses]

section paint
open Wilson
open Matrix (of)
variable {G : Gauge} {t n : ℕ} {σ A : ℝ}

private lemma div_ray {α : Type} [Fintype α] {f : Phase α → ℂ} (h : Firm σ A f) (hv : Rays n (f ∘ axes)) :
    Rays n (fun p => readable (fun x => (market f 0 x).re) (axes p)) := by
  intro p
  have he : (fun x : ℝ => star (f (-axes (x • p)))) =O[cutRay] (fun x => x^n) := by
    have H := hv (-p)
    simpa only [Function.comp_apply,isBigO_iff, smul_neg,axes_flip,norm_star] using H
  simp_rw [re_cast h (axes_real _),div_eq_inv_mul]
  exact ((hv p).add he).const_mul_left _

private def actualRate (s : ℝ) (t : ℕ) : ℝ := (2*((1+s/4)/(s/4)))^(Fintype.card (Keys t))
private lemma rate_pos (s : ℝ) (h : 0<s) (t : ℕ) : 0 ≤ actualRate s t := by unfold actualRate; positivity

private lemma insertPaint (f : Picture G t) {u v : ℝ} (h : Features f u v) (hs : 0 < σ)
    (g : Ink G (t+1) → CurRun (t+1) → Space t → ℂ)
    (hg : ∀ i j, Firm σ A (g i j)) (hf : ∀ p : Corn (Keys t), ∀ i b, fromCurl (plotted (axes p)) (fun y => g i y (axes p)) b=f i b (axes p))
    {n : ℕ} (hj : ∀ i j, Rays n (g i j ∘ axes)) :
    ∃ P : Skin G t, Shades P f (σ/2) (A*(actualRate σ t * reserve (picker G (t+1)))) ∧
      ∀ a i, Rays n (readable (P a i) ∘ axes) := by
  let M := picker G (t+1)
  let V a i (x : Shift (Keys t)) := (market (g i a) 0 x).re
  let P a i x := (M*ᵥ fun j => V a j x) i
  have hv a i : Width (σ/2) (A*actualRate σ t) (V a i) := by
    let w := hg i a
    exact Work.F07.widthRealPart (w.1.issues w.2 _ (σ/4) (by positivity) (by positivity) (by linarith))
  have hw a i p := reserve_read (hv a) (by positivity) M i p
  refine ⟨P, ⟨fun a i => ?_, fun p i b => ?_, fun a x => picks (V a · x)⟩,fun a i => ?_⟩
  · rw [← mul_assoc]; exact reserve_cost (hv a) M i
  · have he x : fromCurl (plotted (axes p)) (fun a => readable (V a x) (axes p)) b=f x b (axes p) :=
      real_rescue _ (h.born x) _ (hg x) (fun p b => hf p x b) _ _
    unfold fromCurl P
    simp_rw [hw]
    simp only [Matrix.mulVec,dotProduct, mul_sum]; rw [sum_comm]
    calc
      _ = ∑ j, (approached M i j)*(fromCurl (plotted (axes p)) (fun a => readable (V a j) (axes p)) b) := ?_
      _ = _ := ?_
    · unfold fromCurl; refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun k _ => mul_left_comm ..
    simp_rw [he]; exact congr_fun (ink_retain _ (h.paint p b)) i
  intro p
  simp only [Function.comp_apply,P]; simp_rw [hw]
  unfold Matrix.mulVec dotProduct
  apply Asymptotics.IsBigO.sum; intro j _
  exact (div_ray (hg j a) (hj j a) p).const_mul_left _

theorem veins_width (G : Gauge) (σ : ℝ) (hs : 0<σ) : ∃ K : ℝ, 0≤K ∧
    ∀ (A : ℝ) (s : ℕ) (f : Picture G 1), 0 ≤ A → Features f σ A →
    (∀ i j, Rays (s+2) (f i j ∘ axes)) →
    ∃ R : Skin G 1, Shades R f (σ/32768) (A*K) ∧ ∀ a i, Rays s (readable (R a i) ∘ axes) := by
  obtain ⟨w,C,hEq,hp,_,hC,H⟩ := bothleg_width σ hs
  have hw : σ/32768 = w/2 := by rw [hEq]; ring
  rw [hw]
  refine ⟨C*(actualRate w 1 * reserve (picker G (1+1))),
    mul_nonneg hC (mul_nonneg (rate_pos w hp _) (pay_reserve _)), fun A s f ha h hv => ?_⟩
  choose g hg hh he using fun i => H A s (f i) ha (h.solid i) (h.wall i) (hv i)
  rw [← mul_assoc]; exact insertPaint f h hp g hg (fun p i => he i p) hh

end paint

#print axioms bothleg_width
#print axioms veins_width
end YM.OctoberShell
