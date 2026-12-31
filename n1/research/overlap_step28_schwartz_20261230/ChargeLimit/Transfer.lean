import ChargeLimit.CompactTests

/-! Compact conditions are invariant under restriction to the polynomial
domain. In particular the original sector may have an unnecessarily
large unbounded-operator domain. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.CoreDomain
variable {T : QuantumTheory} (V : Kinematics T) (V' : Kinematics (model V))

lemma incl_dagger (l : Paper.Field) (f : Test) (u : (model V).domain) :
    incl V (dagger (model V) l f u) = dagger T l f (incl V u) := by
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,incl_field]

lemma incl_vec (w : Word) : incl V (vec V' w) = vec V w :=
  incl_product V w (vacuum V')

lemma incl_div (z y : ℂ) (α : Fin 4) (f : Test) (u : (model V).domain) :
    incl V (divCurrent (model V) z y α f u) = divCurrent T z y α f (incl V u) := by
  simp only [divCurrent,LinearMap.sum_apply,map_sum,incl_current]

lemma incl_inner (u v : (model V).domain) :
    ⟪(u:(model V).H),(v:(model V).H)⟫_ℂ = ⟪(incl V u:T.H),(incl V v:T.H)⟫_ℂ := rfl

lemma incl_drift (k : Fin 4 → ℂ) (l : Paper.Field) (f : Test) (u v : (model V).domain) :
    drift k ((model V).field l f) (dagger (model V) l f) u v =
      drift k (T.field l f) (dagger T l f) (incl V u) (incl V v) := by
  have he (b d : (model V).domain) :
      momentumForm (model V) k b d = momentumForm T k (incl V b) (incl V d) := rfl
  rw [drift,drift,he,he,incl_field,incl_dagger]

lemma incl_variation (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) (u v : (model V).domain) :
    variation (model V) w α b f u v = variation T w α b f (incl V u) (incl V v) := rfl

lemma divergence_test (z y : ℂ) :
    DivergenceTest V' z y ↔ DivergenceTest V z y := by
  simp only [DivergenceTest,incl_inner V,incl_div,incl_vec]

lemma single_test (z y w : ℂ) : SingleTest V' z y w ↔ SingleTest V z y w := by
  simp only [SingleTest,incl_variation V,incl_inner V,δ,LinearMap.sub_apply,
    Module.End.mul_apply,LinearMap.smul_apply,map_sub,map_smul,incl_field,incl_vec,
    leftTest,incl_current]

def Lifted (C' : ℕ → Op (model V)) (C : ℕ → Op T) : Prop :=
  ∀ n u, incl V (C' n u) = C n (incl V u)

lemma left_lift (z y : ℂ) (α : Fin 2) :
    Lifted V (leftTest (model V) z y α) (leftTest T z y α) :=
  fun _ _ => incl_current V _ _ _ _ _ _

lemma right_lift (z y : ℂ) (α : Fin 2) :
    Lifted V (rightTest (model V) z y α) (rightTest T z y α) :=
  fun _ _ => incl_star V _ _ _ _ _ _

lemma double_test {J' K' : ℕ → Op (model V)} {J K : ℕ → Op T}
    (hJ : Lifted V J' J) (hK : Lifted V K' K) (k : Fin 4 → ℂ) :
    DoubleTest V' J' K' k ↔ DoubleTest V J K k := by
  unfold Lifted at hJ hK
  simp only [DoubleTest,incl_drift V,incl_inner V,twice,δ,LinearMap.add_apply,
    LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,map_add,map_sub,
    map_smul,incl_field,incl_vec,hJ,hK]

theorem ward_data (z y w : ℂ) : WardData V' z y w ↔ WardData V z y w := by
  have he := trace V V' z y
  constructor
  · intro h
    exact ⟨h.w_ne,(divergence_test V V' z y).mp h.conserved,he.symm.trans h.trace,
      (single_test V V' z y w).mp h.bilinear,
      fun α β => (double_test V V' (left_lift V z y α) (right_lift V z y β) _).mp
        (h.mixed α β),
      fun α β => (double_test V V' (left_lift V z y α) (left_lift V z y β) _).mp
        (h.zero α β)⟩
  · intro h
    exact ⟨h.w_ne,(divergence_test V V' z y).mpr h.conserved,he.trans h.trace,
      (single_test V V' z y w).mpr h.bilinear,
      fun α β => (double_test V V' (left_lift V z y α) (right_lift V z y β) _).mpr
        (h.mixed α β),
      fun α β => (double_test V V' (left_lift V z y α) (left_lift V z y β) _).mpr
        (h.zero α β)⟩

/-- Restrict an existing target witness, using no word-domain or core
assumption on its original operator domain. -/
def restrictSUSY (a : Supersymmetry T) : Supersymmetry (model V) where
  Q α := (a.Q α).comp (incl V)
  Qstar α := (a.Qstar α).comp (incl V)
  adjoint α u v := a.adjoint α (incl V u) (incl V v)
  algebra α β u v := a.algebra α β (incl V u) (incl V v)
  algebra_zero α β u v := a.algebra_zero α β (incl V u) (incl V v)
  vacuum α u h := a.vacuum α (incl V u) h
  covariant b A α u v h := a.covariant b A α (incl V u) (incl V v) h
  z := a.z
  y := a.y
  conserved := conservation V a.conserved
  charge α h hh u v := by
    apply (a.charge α h hh (incl V u) (incl V v)).congr'
    refine Eventually.of_forall fun n => ?_
    simp only [incl_inner V,incl_current]
  w := a.w
  w_ne := a.w_ne
  transformation α b f g u v h := a.transformation α b f g (incl V u) (incl V v) h

/-- On an arbitrary Wightman domain, compact tests characterize
supersymmetry on the domain actually needed in the target. -/
theorem core_iff (W : SectorBase T) (z y w : ℂ) :
    WardData (kinBase W) z y w ↔
      ∃ a : Supersymmetry (model (kinBase W)), a.z = z ∧ a.y = y ∧ a.w = w :=
  (ward_data (kinBase W) (kinBase (prior (kinBase W) W)) z y w).symm.trans
    (ward_iff (word_domain (kinBase W) W))

theorem necessary (W : SectorBase T) (a : Supersymmetry T) :
    WardData (kinBase W) a.z a.y a.w :=
  (core_iff W a.z a.y a.w).mpr ⟨restrictSUSY (kinBase W) a,rfl,rfl,rfl⟩

end ChargeLimit.Physical.CoreDomain
