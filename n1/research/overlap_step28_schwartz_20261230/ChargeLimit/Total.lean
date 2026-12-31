import ChargeLimit.Stability

/-! Testing the identities on compact spectator words suffices. We
must justify this with convergence in the relevant graph norms, not
just cyclicity. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : SectorBase T} {A B E E' : Op T}

def vec (K : Kinematics T) (w : Word) : T.domain := product T w (vacuum K)

def Tracks (W : SectorBase T) (A : Op T) : Prop :=
  ∀ w, Tendsto (fun n => (A (vec (kinBase W) (truncate n w)):T.H)) atTop
    (𝓝 (A (vec (kinBase W) w):T.H))

lemma cut_tendsto (f : Test) : Tendsto (fun n => cut n f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ X ℂ).tendsto_nhds]
  rintro ⟨i,j⟩ ε hε
  exact ((cut_rapid i j f).vanish (fun _ => apply_nonneg _ _)).eventually (gt_mem_nhds hε)

lemma cut_fixed {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, cut n f = f := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  filter_upwards [radius_top.eventually (eventually_ge_atTop C)] with n hn
  ext x
  by_cases hx : f x = 0
  · simp [hx]
  · exact cut_one n f x ((hC x (subset_tsupport _ hx)).trans hn)

lemma tracks_field (W : SectorBase T) (l : Paper.Field) {f : Test}
    (hf : HasCompactSupport (⇑f)) : Tracks W (T.field l f) := by
  intro w
  apply (Channel.word_cuts (kinBase W) W.tempered ((l,f)::w)).congr'
  filter_upwards [cut_fixed hf] with n hn
  simp [vec,truncate,product,hn]

lemma tracks_dagger (W : SectorBase T) (l : Paper.Field) {f : Test}
    (hf : HasCompactSupport (⇑f)) : Tracks W (dagger T l f) := by
  have hg : HasCompactSupport (⇑(mirror f)) := by
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]
  intro w
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul]
  exact tendsto_finsetSum _ fun m _ => (tracks_field W m hg w).const_smul _

lemma vec_cuts (W : SectorBase T) (w : Word) :
    Tendsto (fun n => (vec (kinBase W) (truncate n w):T.H)) atTop (𝓝 (vec (kinBase W) w:T.H)) :=
  Channel.word_cuts _ W.tempered w

lemma word_test (D : WordCore W) (f : T.domain → ℂ) (ρ : ℂ → ℂ)
    (ha : ∀ u v, f (u+v) = f u + f v) (hs : ∀ t v, f (t • v) = ρ t * f v)
    (hc : ∀ w, Tendsto (fun n => f (vec (kinBase W) (truncate n w))) atTop (𝓝 (f (vec (kinBase W) w))))
    (h : ∀ w, CompactWord w → f (vec (kinBase W) w) = 0) (v : T.domain) : f v = 0 := by
  induction D v using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,rfl⟩ := hu
    exact tendsto_nhds_unique ((hc w).congr' (Eventually.of_forall fun n =>
      h _ (truncated_compact n w))) tendsto_const_nhds
  | zero => simpa using (ha 0 0).symm
  | add u v _ _ hu hv => rw [ha,hu,hv,add_zero]
  | smul t v _ hv => rw [hs,hv,mul_zero]

/-- Compact vacuum words determine vectors. -/
lemma compact_detect (D : WordCore W) {x y : T.H}
    (h : ∀ w, CompactWord w → ⟪(vec (kinBase W) w:T.H),x⟫_ℂ = ⟪(vec (kinBase W) w:T.H),y⟫_ℂ) :
    x = y := by
  apply (domain_dense W).eq_of_inner_right ℂ
  intro u hu
  refine sub_eq_zero.mp (word_test D (fun b => ⟪(b:T.H),x⟫_ℂ - ⟪(b:T.H),y⟫_ℂ)
    star ?_ ?_ ?_ (fun w hw => sub_eq_zero.mpr (h w hw)) ⟨u,hu⟩)
  · intro b c
    simp only [Submodule.coe_add,inner_add_left]
    ring
  · intro t b
    simp only [Submodule.coe_smul,inner_smul_left,mul_sub,Complex.star_def]
  · exact fun w => ((vec_cuts W w).inner (𝕜:=ℂ) tendsto_const_nhds).sub
      ((vec_cuts W w).inner (𝕜:=ℂ) tendsto_const_nhds)

lemma compact_operator (D : WordCore W) (hE : Adj E E')
    (h : ∀ u v, CompactWord u → CompactWord v →
      ⟪(vec (kinBase W) u:T.H),(E (vec (kinBase W) v):T.H)⟫_ℂ = 0) : E = 0 := by
  have hv (v : Word) (hvc : CompactWord v) : (E (vec (kinBase W) v):T.H) = 0 :=
    compact_detect D fun u huc => by rw [h u v huc hvc,inner_zero_right]
  have ha (b : T.domain) : (E' b:T.H) = 0 := by
    apply compact_detect D
    intro v hvc
    rw [← hE.symm,hv v hvc,inner_zero_left,inner_zero_right]
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  apply compact_detect D
  intro u _
  rw [← hE,ha,inner_zero_left,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

def flipped (T : QuantumTheory) (k : Fin 4 → ℂ) (u : T.H) (v : T.domain) :=
  ∑ μ, k μ * ⟪u,T.momentum μ v⟫_ℂ

lemma flipped_eq (W : SectorBase T) (k : Fin 4 → ℂ) (u v : T.domain) :
    momentumForm T k u v = flipped T k u v :=
  Finset.sum_congr rfl fun _ _ => congrArg _ (momentum_symmetric W _ _ _)

lemma continuous_flipped (k : Fin 4 → ℂ) (v : T.domain) : Continuous (flipped T k · v) := by
  unfold flipped
  fun_prop

/-- To extend in the bra, move both generators to the fixed ket.
To extend in the ket, keep both on the fixed bra. -/
theorem compact_drift (D : WordCore W) (k : Fin 4 → ℂ) (hE : Adj E E')
    (hA : Tracks W A) (hB : Tracks W B)
    (h : ∀ u v, CompactWord u → CompactWord v →
      ⟪(vec (kinBase W) u:T.H),(E (vec (kinBase W) v):T.H)⟫_ℂ =
        drift k A B (vec (kinBase W) u) (vec (kinBase W) v)) (u v : T.domain) :
    ⟪(u:T.H),(E v:T.H)⟫_ℂ = drift k A B u v := by
  have hb (l : Word) (hl : CompactWord l) (b : T.domain) :
      ⟪(b:T.H),(E (vec (kinBase W) l):T.H)⟫_ℂ = drift k A B b (vec (kinBase W) l) := by
    let x := vec (kinBase W) l
    simp only [drift,flipped_eq W]
    change ⟪(b:T.H),(E x:T.H)⟫_ℂ = flipped T k b (A x) - flipped T k (B b) x
    refine sub_eq_zero.mp (word_test D (fun a =>
      ⟪(a:T.H),(E x:T.H)⟫_ℂ - (flipped T k a (A x) - flipped T k (B a) x))
      star ?_ ?_ ?_ ?_ b)
    · intro a c
      simp only [map_add,Submodule.coe_add,flipped,inner_add_left,mul_add,Finset.sum_add_distrib]
      ring
    · intro t a
      simp only [map_smul,Complex.star_def,Submodule.coe_smul,flipped,inner_smul_left,mul_sub,Finset.mul_sum]
      congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro w
      exact ((vec_cuts W w).inner (𝕜:=ℂ) tendsto_const_nhds).sub
        (((continuous_flipped k (A x)).continuousAt.tendsto.comp (vec_cuts W w)).sub
        ((continuous_flipped k x).continuousAt.tendsto.comp (hB w)))
    · intro w hw
      exact sub_eq_zero.mpr (by simpa only [x,drift,flipped_eq W] using h w l hw hl)
  rw [← hE]
  refine sub_eq_zero.mp (word_test D
    (fun a => ⟪(E' u:T.H),(a:T.H)⟫_ℂ - drift k A B u a) id ?_ ?_ ?_ ?_ v)
  · intro a b
    simp only [drift,momentumForm,map_add,Submodule.coe_add,inner_add_right,mul_add,
      Finset.sum_add_distrib]
    ring
  · intro t a
    simp only [drift,momentumForm,map_smul,Submodule.coe_smul,inner_smul_right,mul_sub,
      Finset.mul_sum,id_eq]
    congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · intro w
    exact ((tendsto_const_nhds (x:=(E' u:T.H))).inner (𝕜:=ℂ) (vec_cuts W w)).sub
      (((continuous_momentumForm k u).continuousAt.tendsto.comp (hA w)).sub
       ((continuous_momentumForm k (B u)).continuousAt.tendsto.comp (vec_cuts W w)))
  · intro w hw
    exact sub_eq_zero.mpr ((hE _ _).trans (hb w hw u))

end ChargeLimit.Physical
