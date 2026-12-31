import ChargeLimit.TargetLimits
import ChargeLimit.Sector
import ChargeLimit.Insertions

/-! Necessity of the compact local laws. Only on a compact vacuum word
do we use that a charge vector belongs to the field domain. This fact
is proved from finite stabilization and the weak limit. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ} {c : conserved T z y}
  {J K : Current T} {k : Fin 4 → ℂ} {A B : Op T} {s : ℂ} {i j : ℕ}

namespace Channel
variable (p : Channel (kinBase W) J) (r : Channel (kinBase W) K)

lemma compact_value (p : Channel (kinBase W) J) (v : Word) (hv : CompactWord v) :
    ∃ x : T.domain, p.q (vec (kinBase W) v) = (x:T.H) := by
  obtain ⟨_,he⟩ := (p.strong.compact v hv).exists
  exact ⟨_,he.symm⟩

lemma action_at (p : Channel (kinBase W) J) (h : Adj A B) (hi : StableAt J A s i)
    (u v : T.domain) :
    ⟪(u:T.H),(δ (J.J standard i) A s v:T.H)⟫_ℂ =
      ⟪p.starQ u,(A v:T.H)⟫_ℂ - s * ⟪(B u:T.H),p.q v⟫_ℂ := by
  rw [p.adj]
  have ht := (p.weak (A v) standard u).sub ((p.weak v standard (B u)).const_mul s)
  apply tendsto_nhds_unique (tendsto_const_nhds (f:=atTop (α:=ℕ)))
  apply ht.congr'
  filter_upwards [hi] with n hn
  rw [hn]
  simp only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,h _ _]

lemma action_vector (p : Channel (kinBase W) J) (h : Adj A B) (hi : StableAt J A s i)
    {v x : T.domain} (hx : p.q v = (x:T.H)) :
    (δ (J.J standard i) A s v:T.H) = p.q (A v) - s • (A x:T.H) := by
  apply (domain_dense W).eq_of_inner_right ℂ
  intro u hu
  have he := p.action_at (W:=W) h hi ⟨u,hu⟩ v
  rw [p.adj,hx,h _ _] at he
  simpa only [inner_sub_right,inner_smul_right] using he

lemma nested (h : Adj A B) (hs : s*s = 1) (hi : StableAt K A s i)
    (hj : StableAt J (δ (K.J standard i) A s) (-s) j)
    (u v x y : T.domain) (hx : p.q v = (x:T.H)) (hy : r.q v = (y:T.H)) :
    ⟪(u:T.H),(δ (J.J standard j) (δ (K.J standard i) A s) (-s) v:T.H)⟫_ℂ =
      ⟪p.starQ u,r.q (A v)⟫_ℂ - ⟪r.starQ (B u),p.q v⟫_ℂ +
      s * (⟪r.starQ u,(A x:T.H)⟫_ℂ - ⟪p.starQ u,(A y:T.H)⟫_ℂ) := by
  obtain ⟨_,hK⟩ := r.finite i
  obtain ⟨_,he⟩ := hK.action h s
  rw [p.action_at (W:=W) he hj,hx,he _ _,r.action_vector (W:=W) h hi hy,r.action_at (W:=W) h hi,
    ← r.adj,inner_sub_right,inner_smul_right]
  linear_combination -⟪r.starQ (B u),(x:T.H)⟫_ℂ * hs

theorem necessary (h : ∀ u v : T.domain, p.form r u v = momentumForm T k u v) :
    CompactClosure (kinBase W) J K k := by
  intro l f hf b d _ hd
  let u := vec (kinBase W) b
  let v := vec (kinBase W) d
  obtain ⟨x,hx⟩ := p.compact_value (W:=W) d hd
  obtain ⟨y,hy⟩ := r.compact_value (W:=W) d hd
  have hJ := fixed_field (kinBase W) J l f hf
  have hK := fixed_field (kinBase W) K l f hf
  have ha := field_adj (kinBase W) l f
  filter_upwards [hJ,hK] with i hi gi
  filter_upwards [hJ.action (kinBase W) K i,hK.action (kinBase W) J i] with j hj gj
  rw [twice,LinearMap.add_apply,Submodule.coe_add,inner_add_right,
    p.nested (W:=W) r ha (sign_sq _) gi hj u v x y hx hy,
    r.nested (W:=W) p ha (sign_sq _) hi gj u v y x hy hx,
    drift,← h,← h]
  unfold form
  ring

end Channel

namespace FromTarget
variable (W₀ : SectorBase T) (a : Supersymmetry T)

/-- Necessity of the scalar test for the *original* domain, without
any word-domain condition. -/
theorem trace (W₀ : SectorBase T) (a : Supersymmetry T) :
    Cells.trace (kinBase W₀) a.z a.y = 0 := by
  apply Cells.fixed_vacuum_obstruction
  intro α b
  have h₁ := direct_limit a α (vacuum (kinBase W₀)) standard b
  have h₂ := opposite_limit W₀ a α (vacuum (kinBase W₀)) standard b
  obtain ⟨hQ,hS⟩ := a.vacuum α (vacuum (kinBase W₀)) rfl
  rw [hQ,inner_zero_right] at h₁
  rw [hS,inner_zero_right] at h₂
  exact ⟨h₁,h₂⟩

theorem limits (D : WordCore W) (a : Supersymmetry T) :
    LimitPair (kinBase W) (conservation a) a.Q a.Qstar := by
  obtain ⟨⟨Q,S⟩,p,_⟩ := (Cells.charge_criterion W D (conservation a)).mpr (trace W a)
  have hQ : Q = a.Q := funext fun α =>
    Represents.unique (domain_dense W) (p.weak α) (direct_limit a α)
  have hS : S = a.Qstar := funext fun α =>
    Represents.unique (domain_dense W) (p.weakStar α) (opposite_limit W a α)
  subst Q S
  exact p

theorem bilinear (D : WordCore W) (a : Supersymmetry T) :
    BilinearLaw (conservation a) a.w := by
  have p := limits D a
  intro α u f hf
  have he := field_adj (kinBase W) (.bilinear u) f
  rw [bilinear_dagger] at he
  have hs : Fixed (direct (conservation a) α) (T.field (.bilinear u) f) 1 :=
    fixed_field (kinBase W) _ _ _ hf
  filter_upwards [hs] with i hi
  intro ψ χ
  rw [(p.plus α).action_at (W:=W) he hi,(p.plus α).adj,one_mul]
  exact a.transformation α u f (mirror f) ψ χ (mirror_apply f)

theorem local_laws (D : WordCore W) (a : Supersymmetry T) :
    LocalLaws (kinBase W) (conservation a) a.w where
  trace := trace W a
  w_ne := a.w_ne
  bilinear := bilinear D a
  mixed α β := by
    let p := limits D a
    apply CompactClosure.extend D
    exact (p.plus α).necessary (W:=W) (p.minus β) fun u v =>
      (a.algebra α β u v).trans (momentumForm_mixed W α β u v).symm
  zero α β := by
    let p := limits D a
    apply CompactClosure.extend D
    apply (p.plus α).necessary (W:=W) (p.plus β)
    intro u v
    simpa only [momentumForm,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
      using! a.algebra_zero α β u v

end FromTarget

theorem sector_iff (D : WordCore W) :
    Nonempty (Supersymmetry T) ↔ LocalSector (kinBase W) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.z,a.y,a.w,FromTarget.conservation a,FromTarget.local_laws D a⟩
  · exact LocalSector.sufficient D

end ChargeLimit.Physical
