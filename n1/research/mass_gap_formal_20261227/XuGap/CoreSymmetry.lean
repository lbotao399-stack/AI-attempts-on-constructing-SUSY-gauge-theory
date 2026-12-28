import XuGap.LocalCore

/-!
# Unitary transport of simultaneous local approximations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}

structure CoreSymmetry (D : Submodule ℂ H) where
  U : H ≃ₗᵢ[ℂ] H
  V : D ≃ₗ[ℂ] D
  agree : ∀ x, (V x : H) = U x

variable (T : CoreSymmetry D)

def CoreSymmetry.map (a : CoreField D) : CoreField D where
  act := T.V.conj a.act
  back := T.V.conj a.back
  formal x y := by
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,T.agree,T.agree]
    have he (z : D) : T.U (T.V.symm z) = (z : H) := by
      rw [← T.agree,LinearEquiv.apply_symm_apply]
    calc
      _ = ⟪(a.act (T.V.symm x) : H),(T.V.symm y : H)⟫_ℂ := by
        rw [← T.U.inner_map_map _ (T.V.symm y : H),he y]
      _ = _ := by
        rw [a.formal,← T.U.inner_map_map (T.V.symm x : H),he x]

theorem CoreSymmetry.multiply (a b : Module.End ℂ D) :
    T.V.conj (a*b) = T.V.conj a * T.V.conj b := by
  apply LinearMap.ext
  intro x
  simp only [LinearEquiv.conj_apply_apply,Module.End.mul_apply,LinearEquiv.symm_apply_apply]

variable [CompleteSpace H] {ι : Type} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O W : Set Momentum} {p : Bool} {X : Module.End ℂ R.smooth}

def Carries (T : CoreSymmetry R.smooth) (F : ContinuumFields R ι) (O W : Set Momentum) :=
  ∀ (i : ι) (f : SpaceTest), HasCompactSupport ⇑f → tsupport f ⊆ O →
    LocalPolynomial F W (F.parity i) (T.V.conj (F.smear i f).act)

variable {T : CoreSymmetry R.smooth}

theorem Carries.polynomial (h : Carries T F O W) (a : LocalPolynomial F O p X) :
    LocalPolynomial F W p (T.V.conj X) := by
  induction a with
  | zero b => rw [map_zero]; exact .zero _
  | unit =>
    have h1 : T.V.conj 1 = 1 := by
      apply LinearMap.ext
      intro x
      simp [LinearEquiv.conj_apply_apply]
    rw [h1]
    exact .unit
  | basic i f hf hs => exact h i f hf hs
  | add _ _ a b => rw [map_add]; exact .add a b
  | scale z _ a => rw [map_smul]; exact .scale z a
  | product _ _ a b => rw [T.multiply]; exact .product a b

theorem Carries.vector (h : Carries T F O W) {x : R.smooth} {u v : H}
    (a : LocalVector F O p x u v) :
    LocalVector F W p (T.V x) (T.U u) (T.U v) := by
  obtain ⟨b,hb,tb⟩ := mem_closure_iff_seq_limit.mp a
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => (T.U (b n).1,T.U (b n).2),?_,
    ((T.U.continuous.tendsto u).comp tb.fst_nhds).prodMk_nhds
      ((T.U.continuous.tendsto v).comp tb.snd_nhds)⟩
  intro n
  obtain ⟨A,hA,e⟩ := hb n
  refine ⟨T.map A,⟨h.polynomial hA.1,h.polynomial hA.2⟩,?_⟩
  simp only [e,CoreSymmetry.map,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,T.agree]

#print axioms XuGap.CoreSymmetry.multiply
#print axioms XuGap.Carries.polynomial
#print axioms XuGap.Carries.vector

end XuGap
