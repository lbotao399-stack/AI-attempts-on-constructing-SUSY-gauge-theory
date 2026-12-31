import ChargeLimit.CompactAlgebra
import ChargeLimit.Uniform

/-! Passing the compact local double action to the target forms. The
outer cutoff sees a fixed field polynomial and its formal adjoint. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {A B C D : Op T} {s t : ℂ} {J K : Current T}
  {k : Fin 4 → ℂ} {W : Kinematics T} {z y : ℂ}

lemma Adj.sub (h : Adj A B) (g : Adj C D) : Adj (A-C) (B-D) := by
  intro u v
  simp only [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_left,inner_sub_right,h _ _,g _ _]

lemma Adj.action (h : Adj A B) (g : Adj C D) (s : ℂ) :
    ∃ E, Adj (δ A C s) E := ⟨_,(h.mul g).sub ((g.mul h).smul s)⟩

structure Channel (W : Kinematics T) (J : Current T) where
  q : T.domain →ₗ[ℂ] T.H
  starQ : T.domain →ₗ[ℂ] T.H
  adj : ∀ u v : T.domain, ⟪starQ u,(v:T.H)⟫_ℂ = ⟪(u:T.H),q v⟫_ℂ
  finite : ∀ n, ∃ L, Adj (J.J standard n) L
  weak : Represents J.J q
  strong : Strong W J q
  vacuum : q (Physical.vacuum W) = 0

variable {Q S : Charge T} {c : conserved T z y}

def LimitPair.plus (a : LimitPair W c Q S) (α : Fin 2) : Channel W (direct c α) where
  q := Q α
  starQ := S α
  adj := a.adjoint α
  finite _ := ⟨_,current_adj W _ _ _ _ _⟩
  weak := a.weak α
  strong := a.strong α
  vacuum := (a.vacuum α _ rfl).1

def LimitPair.minus (a : LimitPair W c Q S) (α : Fin 2) : Channel W (opposite W c α) where
  q := S α
  starQ := Q α
  adj u v := by
    have he := congrArg (star : ℂ → ℂ) (a.adjoint α v u)
    simpa only [Complex.star_def,inner_conj_symm] using he.symm
  finite n := ⟨_,(current_adj W _ _ _ _ _).symm⟩
  weak := a.weakStar α
  strong := a.strongStar α
  vacuum := (a.vacuum α _ rfl).2

namespace Channel
variable (p : Channel W J) (r : Channel W K)

theorem outer (p : Channel W J) (hA : Adj A B) (s : ℂ) (u : T.domain) :
    Tendsto (fun j => ⟪(u:T.H),(δ (J.J standard j) A s (Physical.vacuum W):T.H)⟫_ℂ)
      atTop (𝓝 ⟪p.starQ u,(A (Physical.vacuum W):T.H)⟫_ℂ) := by
  have hv := p.weak (Physical.vacuum W) standard (B u)
  rw [p.vacuum,inner_zero_right] at hv
  have ht := (p.weak (A (Physical.vacuum W)) standard u).sub (hv.const_mul s)
  rw [p.adj]
  simpa only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,
    hA _ _,mul_zero,sub_zero] using ht

def form (u v : T.domain) : ℂ :=
  ⟪p.starQ u,r.q v⟫_ℂ + ⟪r.starQ u,p.q v⟫_ℂ

/-- The same finite inner radius i works for the two terms. It is fixed
before the limit in j. -/
theorem on_compact (W₀ : SectorBase T) (law : ClosureLaw J K k) (u : T.domain)
    (w : Word) (hw : CompactWord w) :
    p.form r u (product T w (Physical.vacuum W)) =
      momentumForm T k u (product T w (Physical.vacuum W)) := by
  obtain ⟨i,hi,hp,hr⟩ := ((law.word W w hw).and
    ((p.strong.compact w hw).and (r.strong.compact w hw))).exists
  obtain ⟨P,hP⟩ := p.finite i
  obtain ⟨R,hR⟩ := r.finite i
  obtain ⟨P',hP'⟩ := hP.action (product_adj W w) (sign (grade w))
  obtain ⟨R',hR'⟩ := hR.action (product_adj W w) (sign (grade w))
  have ht := (p.outer hR' (-(sign (grade w))) u).add (r.outer hP' (-(sign (grade w))) u)
  rw [hp,hr] at ht
  have he := ht.congr' (hi.mono fun j hj => by
    simpa only [twice,LinearMap.add_apply,Submodule.coe_add,inner_add_right] using
      hj u (Physical.vacuum W))
  exact (tendsto_nhds_unique he tendsto_const_nhds).trans
    (drift_vacuum W₀ k _ _ u)

theorem strong_cuts (p : Channel W J) (ht : Tempered T) (w : Word) :
    Tendsto (fun n => p.q (product T (truncate n w) (Physical.vacuum W))) atTop
      (𝓝 (p.q (product T w (Physical.vacuum W)))) := by
  let G := graphEnergy W ht
  have he := bracket_rapid (Physical.vacuum W) (sign (grade w)) (word_acts W G w).1
    ((J.odd 3).acts G standard.rescaled.grows)
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mpr
    (he.vanish fun _ => norm_nonneg _)).add (p.strong w standard)
  simp only [Current.J,sub_add_cancel,zero_add] at hs
  obtain ⟨C,hC⟩ := word_plateau J W standard
  apply hs.congr'
  filter_upwards [fits C] with n hn
  obtain ⟨j,hj,hq⟩ := ((length_top.eventually (eventually_ge_atTop (C*radius n))).and
    (p.strong.compact _ (truncated_compact n w))).exists
  erw [hC n n j hn hj,← grade_truncate n w]
  exact hq

lemma word_cuts (W : Kinematics T) (ht : Tempered T) (w : Word) :
    Tendsto (fun n => (product T (truncate n w) (Physical.vacuum W):T.H)) atTop
      (𝓝 (product T w (Physical.vacuum W):T.H)) := by
  have he := (word_acts W (graphEnergy W ht) w).1.on_const (Physical.vacuum W)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (he.norm.vanish (fun _ => norm_nonneg _))

theorem on_word (W₀ : SectorBase T) (law : ClosureLaw J K k) (u : T.domain) (w : Word) :
    p.form r u (product T w (Physical.vacuum W)) =
      momentumForm T k u (product T w (Physical.vacuum W)) := by
  have h₁ := (tendsto_const_nhds (x:=p.starQ u)).inner (𝕜:=ℂ) (r.strong_cuts W₀.tempered w)
  have h₂ := (tendsto_const_nhds (x:=r.starQ u)).inner (𝕜:=ℂ) (p.strong_cuts W₀.tempered w)
  have ht := (continuous_momentumForm k u).continuousAt.tendsto.comp
    (word_cuts W W₀.tempered w)
  exact tendsto_nhds_unique ((h₁.add h₂).congr' (Eventually.of_forall fun n =>
    p.on_compact r W₀ law u _ (truncated_compact n w))) ht

theorem algebra (W₀ : SectorBase T) (hD : WordCore W₀) (law : ClosureLaw J K k)
    (u v : T.domain) : p.form r u v = momentumForm T k u v := by
  induction hD v using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact p.on_word r W₀ law u i
  | zero => simp [form,momentumForm]
  | add x y _ _ hx hy =>
    have h : p.form r u (x+y) = p.form r u x + p.form r u y := by
      simp only [form,map_add,inner_add_right]
      ring
    rw [h,hx,hy]
    simp only [momentumForm,Submodule.coe_add,inner_add_right,mul_add,Finset.sum_add_distrib]
  | smul a x _ hx =>
    have h : p.form r u (a • x) = a * p.form r u x := by
      simp only [form,map_smul,inner_smul_right,mul_add]
    rw [h,hx]
    simp only [momentumForm,Submodule.coe_smul,inner_smul_right,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Channel
end ChargeLimit.Physical
