import ChargeLimit.Reverse

/-! A formulation using only compactly smeared vacuum correlations and
translation derivatives. No charge or conservation witness appears even
as a parameter of the compact tests. -/
noncomputable section
open Paper Filter LineDeriv
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}

def divCurrent (T : QuantumTheory) (z y : ℂ) (α : Fin 4) (f : Test) : Op T :=
  ∑ μ, T.supercurrent z y μ α (partialTest f μ)

def DivergenceTest (V : Kinematics T) (z y : ℂ) : Prop :=
  ∀ (α : Fin 4) (f : Test), HasCompactSupport (⇑f) →
    ∀ u v, CompactWord u → CompactWord v →
      ⟪(vec V u:T.H),(divCurrent T z y α f (vec V v):T.H)⟫_ℂ = 0

lemma div_adj (V : Kinematics T) (z y : ℂ) (α : Fin 4) (f : Test) :
    ∃ A, Adj (divCurrent T z y α f) A :=
  ⟨_,Adj.sum Finset.univ fun μ _ => current_adj V z y μ α (partialTest f μ)⟩

lemma div_continuous (W : SectorBase T) (z y : ℂ) (α : Fin 4) (u v : T.domain) :
    Continuous (fun f => ⟪(u:T.H),(divCurrent T z y α f v:T.H)⟫_ℂ) := by
  simp only [divCurrent,QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]
  apply continuous_finsetSum
  intro μ _
  iterate 3
    apply continuous_finsetSum
    intro _ _
  exact continuous_const.mul ((W.tempered _ u v).comp
    (lineDerivOpCLM ℝ Test (EuclideanSpace.single μ (1:ℝ)) : Test →L[ℝ] Test).continuous)

theorem divergence_iff (D : WordCore W) :
    DivergenceTest (kinBase W) z y ↔ conserved T z y := by
  constructor
  · intro h α F dF hd
    have h₁ : dF = partialTest F := funext fun μ =>
      SchwartzMap.ext (fun x => (hd μ x).trans (partial_eq F μ x).symm)
    rw [h₁]
    have hz (n : ℕ) : divCurrent T z y α (cut n F) = 0 := by
      obtain ⟨_,ha⟩ := div_adj (kinBase W) z y α (cut n F)
      apply compact_operator D ha
      exact h α (cut n F) ((isCompact_closedBall (0:X) _).of_isClosed_subset
        (isClosed_tsupport _) (cut_support n F))
    change divCurrent T z y α F = 0
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LinearMap.zero_apply,Submodule.coe_zero]
    apply (domain_dense W).eq_of_inner_right ℂ
    intro b hb
    have ht := (div_continuous W z y α ⟨b,hb⟩ v).continuousAt.tendsto.comp (cut_tendsto F)
    exact tendsto_nhds_unique ht (by
      simp only [Function.comp_def,hz,LinearMap.zero_apply,Submodule.coe_zero]
      exact tendsto_const_nhds)
  · intro c α f _ u v _ _
    rw [divCurrent,c α f _ (partial_eq f),LinearMap.zero_apply,Submodule.coe_zero,
      inner_zero_right]

def leftTest (T : QuantumTheory) (z y : ℂ) (α : Fin 2) (n : ℕ) :=
  T.supercurrent z y 3 (Fin.castAdd 2 α) (standard n)

def rightTest (T : QuantumTheory) (z y : ℂ) (α : Fin 2) (n : ℕ) :=
  currentStar T z y 3 (Fin.castAdd 2 α) (standard n)

def DoubleTest (V : Kinematics T) (J K : ℕ → Op T) (k : Fin 4 → ℂ) : Prop :=
  ∀ (l : Paper.Field) (f : Test), HasCompactSupport (⇑f) →
    ∀ (u v : Word), CompactWord u → CompactWord v →
      ∀ᶠ i in atTop, ∀ᶠ j in atTop,
        ⟪(vec V u:T.H),(twice J K i j (T.field l f) (sign (parity l)) (vec V v):T.H)⟫_ℂ =
          drift k (T.field l f) (dagger T l f) (vec V u) (vec V v)

def SingleTest (V : Kinematics T) (z y w : ℂ) : Prop :=
  ∀ (α : Fin 2) (u : Bool) (f : Test), HasCompactSupport (⇑f) →
    ∀ (b d : Word), CompactWord b → CompactWord d →
      ∀ᶠ n in atTop, ⟪(vec V b:T.H),(δ (leftTest T z y α n) (T.field (.bilinear u) f)
        1 (vec V d):T.H)⟫_ℂ = variation T w α u f (vec V b) (vec V d)

lemma left_eq (c : conserved T z y) (α : Fin 2) :
    (direct c α).J standard = leftTest T z y α := rfl

lemma right_eq (V : Kinematics T) (c : conserved T z y) (α : Fin 2) :
    (opposite V c α).J standard = rightTest T z y α := rfl

lemma single_eq (V : Kinematics T) (c : conserved T z y) (w : ℂ) :
    CompactBilinear V c w = SingleTest V z y w := by
  unfold CompactBilinear SingleTest
  simp_rw [left_eq]

lemma double_eq (V : Kinematics T) (J K : Current T) (k : Fin 4 → ℂ) :
    CompactClosure V J K k = DoubleTest V (J.J standard) (K.J standard) k := rfl

lemma cross_eq (V : Kinematics T) (c : conserved T z y) (α β : Fin 2) :
    CompactClosure V (direct c α) (opposite V c β) (mixedWeight α β) =
    DoubleTest V (leftTest T z y α) (rightTest T z y β) (mixedWeight α β) := by
  rw [double_eq,left_eq,right_eq]

lemma pure_eq (V : Kinematics T) (c : conserved T z y) (α β : Fin 2) :
    CompactClosure V (direct c α) (direct c β) 0 =
    DoubleTest V (leftTest T z y α) (leftTest T z y β) 0 := by
  rw [double_eq,left_eq,left_eq]

/-- Tests on the given Hilbert space and compact vacuum words. -/
structure WardData (V : Kinematics T) (z y w : ℂ) : Prop where
  w_ne : w ≠ 0
  conserved : DivergenceTest V z y
  trace : Cells.trace V z y = 0
  bilinear : SingleTest V z y w
  mixed : ∀ α β, DoubleTest V (leftTest T z y α) (rightTest T z y β) (mixedWeight α β)
  zero : ∀ α β, DoubleTest V (leftTest T z y α) (leftTest T z y β) 0

theorem WardData.realize (D : WordCore W) (h : WardData (kinBase W) z y w) :
    ∃ a : Supersymmetry T, a.z = z ∧ a.y = y ∧ a.w = w := by
  let c := (divergence_iff D).mp h.conserved
  have hl : LocalLaws (kinBase W) c w := {
    trace := h.trace
    w_ne := h.w_ne
    bilinear := CompactBilinear.extend D ((single_eq (kinBase W) c w).mpr h.bilinear)
    mixed := fun α β => CompactClosure.extend D ((cross_eq (kinBase W) c α β).mpr (h.mixed α β))
    zero := fun α β => CompactClosure.extend D ((pure_eq (kinBase W) c α β).mpr (h.zero α β))
  }
  exact hl.realize D

theorem target_tests (D : WordCore W) (a : Supersymmetry T) :
    WardData (kinBase W) a.z a.y a.w := by
  have h := FromTarget.local_laws D a
  let c := FromTarget.conservation a
  exact ⟨a.w_ne,(divergence_iff D).mpr a.conserved,h.trace,
    (single_eq (kinBase W) c a.w).mp h.bilinear.compact,
    fun α β => (cross_eq (kinBase W) c α β).mp (h.mixed α β).compact,
    fun α β => (pure_eq (kinBase W) c α β).mp (h.zero α β).compact⟩

theorem ward_iff (D : WordCore W) :
    WardData (kinBase W) z y w ↔ ∃ a : Supersymmetry T, a.z = z ∧ a.y = y ∧ a.w = w := by
  refine ⟨WardData.realize D,?_⟩
  rintro ⟨a,rfl,rfl,rfl⟩
  exact target_tests D a

end ChargeLimit.Physical
