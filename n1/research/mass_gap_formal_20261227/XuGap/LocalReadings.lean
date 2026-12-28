import XuGap.LocalCore

/-!
# Closed real subspaces of paired local readings

Real linear combinations use the same adjoint coefficients. Compact
averages are taken in this closed space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}

def CoreField.plus (A B : CoreField D) : CoreField D where
  act := A.act + B.act
  back := A.back + B.back
  formal x y := by
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,
      A.formal,B.formal]

def CoreField.scaled (A : CoreField D) (c : ℂ) : CoreField D where
  act := c • A.act
  back := conj c • A.back
  formal x y := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,
      inner_smul_right,A.formal]

variable [CompleteSpace H] {ι : Type} {R : UnitResolution H}
    (F : ContinuumFields R ι) (O : Set Momentum) (p : Bool) (x : R.smooth)

def localReadings : Submodule ℝ (H × H) where
  carrier := {a : H × H | ∃ A, LocalCorePair F O p A ∧ a = ((A.act x : H),(A.back x : H))}
  zero_mem' := by
    let Z : CoreField R.smooth := ⟨0,0,fun u v => by simp⟩
    exact ⟨Z,⟨.zero _,.zero _⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A.plus B,⟨.add hA.1 hB.1,.add hA.2 hB.2⟩,rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    refine ⟨A.scaled c,⟨.scale _ hA.1,.scale _ hA.2⟩,?_⟩
    simp only [CoreField.scaled,LinearMap.smul_apply,Complex.conj_ofReal,
      Submodule.coe_smul_of_tower,Complex.coe_smul]
    rfl

variable {F O p x}

theorem LocalVector.limit {f g : ℕ → H} {u v : H}
    (h : ∀ n, LocalVector F O p x (f n) (g n)) (hf : Tendsto f atTop (𝓝 u))
    (hg : Tendsto g atTop (𝓝 v)) :
    LocalVector F O p x u v :=
  isClosed_closure.mem_of_tendsto (hf.prodMk_nhds hg) (Eventually.of_forall h)

theorem LocalVector.integral {f g : ℝ → H}
    (h : ∀ t, LocalVector F O p x (f t) (g t))
    (hf : Continuous f) (hg : Continuous g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    LocalVector F O p x (∫ t, f t) (∫ t, g t) := by
  let P := (localReadings F O p x).topologicalClosure
  letI : CompleteSpace P := (localReadings F O p x).isClosed_topologicalClosure.completeSpace_coe
  let u (t) : P := ⟨(f t,g t), h t⟩
  have hu : Continuous u := (hf.prodMk hg).subtype_mk _
  have hc : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (cf.union cg)
    intro t ht
    by_contra hn
    simp only [mem_union,not_or] at hn
    apply ht
    exact Subtype.ext (Prod.ext (not_ne_iff.mp fun hv => hn.1 (subset_tsupport f hv))
      (not_ne_iff.mp fun hv => hn.2 (subset_tsupport g hv)))
  have hi := hu.integrable_of_hasCompactSupport hc (μ := volume)
  have he : (∫ t, (f t,g t)) = (∫ t, f t, ∫ t, g t) := by
    rw [integral_pair (hf.integrable_of_hasCompactSupport cf) (hg.integrable_of_hasCompactSupport cg)]
  change (∫ t, f t, ∫ t, g t) ∈ (P : Set (H × H))
  rw [← he]
  change (∫ t, P.subtypeL (u t)) ∈ _
  rw [P.subtypeL.integral_comp_comm hi]
  exact Subtype.property _

#print axioms XuGap.LocalVector.limit
#print axioms XuGap.LocalVector.integral

end XuGap
