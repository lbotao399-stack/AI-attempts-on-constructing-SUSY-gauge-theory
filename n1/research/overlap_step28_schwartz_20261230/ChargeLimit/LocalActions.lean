import ChargeLimit.CompactOperators
import ChargeLimit.Insertions
import ChargeLimit.Radii

/-! Replace a graded commutator of genuine operators on the compact
domain by a finite local expression. The output carries everything
needed to iterate, including an explicit new localization radius.
The charge limit is only tested with one fixed vector on either side. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical.CompactVectors
variable {T : QuantumTheory} {W : IsWightman T} {L M q : EndD W} {A B : Op T}
  {s t : ℂ} {n m : ℕ} {J : Current T}

/-- A finite operator A on the field domain represents the same
operation as L on the compact domain. -/
def Matches (L : EndD W) (A : Op T) : Prop :=
  ∀ x, incl (kin W) (L x) = A (incl (kin W) x)

def Approx (J : Current T) (q : EndD W) : Prop :=
  ∀ (x : space (kin W)) (b : T.domain), Tendsto (fun i =>
    ⟪(b:T.H),(J.J standard i (incl (kin W) x):T.H)⟫_ℂ) atTop
      (𝓝 ⟪(b:T.H),(q x:T.H)⟫_ℂ)

theorem approx_Q (W : IsWightman T) (a : Supersymmetry T) (α : Fin 2) :
    Approx (direct (FromTarget.conservation a) α) (Q W a α) :=
  fun x b => FromTarget.direct_limit a α (incl _ x) standard b

theorem approx_S (W : IsWightman T) (a : Supersymmetry T) (α : Fin 2) :
    Approx (opposite (kin W) (FromTarget.conservation a) α) (S W a α) :=
  fun x b => FromTarget.opposite_limit (base W) a α (incl _ x) standard b

theorem Matches.bracket (h : Matches L A) (ha : Adj A B) (hq : Approx J q)
    (hs : StableAt J A s n) :
    Matches (W:=W) (δ q L s) (δ (J.J standard n) A s) := by
  intro x
  apply Subtype.ext
  apply (domain_dense (base W)).eq_of_inner_right ℂ
  intro u hu
  let b : T.domain := ⟨u,hu⟩
  have ht := (hq (L x) b).sub ((hq x (B b)).const_mul s)
  have he : ⟪(b:T.H),(incl (kin W) (δ q L s x):T.H)⟫_ℂ =
      ⟪(b:T.H),(q (L x):T.H)⟫_ℂ - s * ⟪(B b:T.H),(q x:T.H)⟫_ℂ := by
    rw [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
      map_sub,map_smul,h,Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,
      ← ha _ _]
    rfl
  refine he.trans (tendsto_nhds_unique ht ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with i hi
  rw [hi]
  simp only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Submodule.coe_sub,
    Submodule.coe_smul,inner_sub_right,inner_smul_right,ha _ _,h x]
  rfl

structure Localized (L : EndD W) (A : Op T) (s : ℂ) (n : ℕ) : Prop where
  agrees : Matches L A
  adjoint : ∃ B, Adj A B
  stable : ∀ (J : Current T) (m : ℕ), n ≤ m → StableAt J A s (innerIndex m)

def insert (W : IsWightman T) (l : Paper.Field) (f : Test)
    (hf : HasCompactSupport (⇑f)) : EndD W :=
  ((T.domain.subtype.comp (T.field l f)).comp (incl (kin W))).codRestrict _ fun x =>
    embed (field l hf (incl_mem x))

theorem insert_localized (W : IsWightman T) (l : Paper.Field) {f : Test} (hf : f ∈ supported n) :
    Localized (insert W l f (supported.compact hf)) (T.field l f) (sign (parity l)) n :=
  ⟨fun _ => rfl,⟨_,field_adj (kin W) l f⟩,fun K _ hm =>
    field_at (kin W) K l (supported.mono hf hm)⟩

theorem Localized.mul (h : Localized L A s n) (g : Localized M B t m) :
    Localized (L*M) (A*B) (s*t) (max n m) := by
  obtain ⟨_,ha⟩ := h.adjoint
  obtain ⟨_,hb⟩ := g.adjoint
  refine ⟨?_,⟨_,ha.mul hb⟩,fun K i hi =>
    (h.stable K _ (le_trans (le_max_left _ _) hi)).mul
      (g.stable K _ (le_trans (le_max_right _ _) hi))⟩
  intro v
  rw [Module.End.mul_apply,h.agrees,g.agrees,Module.End.mul_apply]

theorem Localized.act (h : Localized L A s n) (hq : Approx J q) :
    Localized (W:=W) (δ q L s) (δ (J.J standard (innerIndex n)) A s) (-s)
      (coverRadius (innerIndex n)) := by
  obtain ⟨_,ha⟩ := h.adjoint
  have he : ∃ B, Adj (J.J standard (innerIndex n)) B :=
    (J.odd 3).adjoint (kin W) _
  obtain ⟨_,hj⟩ := he
  refine ⟨h.agrees.bracket ha hq (h.stable _ _ le_rfl),hj.action ha s,?_⟩
  intro K m hm
  have hn : n ≤ m := le_trans (by unfold coverRadius innerIndex; omega) hm
  exact (h.stable K m hn).action
    (odd_at (kin W) K (J.odd 3) (supported.mono (standard_covered (innerIndex n)) hm))

/-- The single-field law of the target as a vector identity on the
common invariant space. It extends by the exact graded Leibniz rule. -/
theorem bilinear (W : IsWightman T) (a : Supersymmetry T)
    (α : Fin 2) (b : Bool) (f : Test) (hf : HasCompactSupport (⇑f)) :
    Matches (W:=W) (δ (Q W a α) (insert W (.bilinear b) f hf) 1) (varied T a.w α b f) := by
  intro x
  apply Subtype.ext
  apply (domain_dense (base W)).eq_of_inner_right ℂ
  intro u hu
  let v : T.domain := ⟨u,hu⟩
  let y := incl (kin W) x
  have ha := field_adj (kin W) (.bilinear b) f
  rw [bilinear_dagger] at ha
  rw [δ,one_smul,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    map_sub,Submodule.coe_sub,inner_sub_right]
  change ⟪(v:T.H),a.Q α (T.field (.bilinear b) f y)⟫_ℂ -
    ⟪(v:T.H),(T.field (.bilinear b) f (incl (kin W) (Q W a α x)):T.H)⟫_ℂ =
    ⟪(v:T.H),(varied T a.w α b f y:T.H)⟫_ℂ
  rw [← ha _ _,varied_inner]
  exact a.transformation α b f (mirror f) v y (mirror_apply f)

end ChargeLimit.Physical.CompactVectors
