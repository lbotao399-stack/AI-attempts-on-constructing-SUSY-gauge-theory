import DirectionAverage

/-! Unbounded momenta on the actual Paper.Space translation representation,
with exactly the strong two-sided derivative domain. The signed two-resolvent
argument proves Mathlib selfadjointness, not merely closability. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra Interval ComplexConjugate
open Filter Set MeasureTheory Step18.Canonical Step19Prep.Actual Paper.CanonicalOS
namespace Step19Prep.Spacetime
variable {u : ℝ} {K : HalfWord 3 u→HalfWord 3 u→ℂ}
  {S : YM.Kernel.Gram K} {h : CorrelationInput 3 u K}
  (F : TranslationFlow S h.translations)

def directionDomain (d : Paper.Space) : Submodule ℂ S.H where
  carrier := {x | ∃ v:S.H,HasDerivAt (orbit F d x) v 0}
  zero_mem' := ⟨0,by
    have h : orbit F d (0:S.H)=fun _=>0 := funext fun t=>by simp [orbit]
    rw [h]; exact hasDerivAt_const _ _⟩
  add_mem' := by
    rintro x y ⟨vx,hx⟩ ⟨vy,hy⟩
    refine ⟨vx+vy,?_⟩
    have h : orbit F d (x+y)=fun t=>orbit F d x t+orbit F d y t := funext fun t=>by
      simp [orbit,map_add]
    rw [h]
    exact hx.add hy
  smul_mem' := by
    rintro c x ⟨vx,hx⟩
    refine ⟨c • vx,?_⟩
    have h : orbit F d (c • x)=fun t=>c • orbit F d x t := funext fun t=>by
      simp [orbit,map_smul]
    rw [h]
    exact hx.const_smul c

theorem directionDomain_dense (d : Paper.Space) : Dense (directionDomain F d : Set S.H) := by
  apply (dirAverage_dense F d).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨_,dirAverage_deriv F d x⟩

theorem strong_direction_derivative (d : Paper.Space) (x : directionDomain F d) :
    HasDerivAt (orbit F d (x:S.H)) (deriv (orbit F d (x:S.H)) 0) 0 := by
  obtain ⟨v,hv⟩ := x.property
  rw [hv.deriv]
  exact hv

theorem strong_direction_derivative_add (d : Paper.Space) (x y : directionDomain F d) :
    deriv (orbit F d (↑(x+y):S.H)) 0=
      deriv (orbit F d (x:S.H)) 0+deriv (orbit F d (y:S.H)) 0 := by
  have h := (strong_direction_derivative F d x).add (strong_direction_derivative F d y)
  have he : (fun t=>orbit F d (x:S.H) t+orbit F d (y:S.H) t)=
      orbit F d (↑(x+y):S.H) := funext fun t=>by simp [orbit,map_add]
  change HasDerivAt (fun t=>orbit F d (x:S.H) t+orbit F d (y:S.H) t) _ 0 at h
  rw [he] at h
  exact h.deriv

theorem strong_direction_derivative_smul (d : Paper.Space) (c : ℂ) (x : directionDomain F d) :
    deriv (orbit F d (↑(c • x):S.H)) 0=c • deriv (orbit F d (x:S.H)) 0 := by
  have h := (strong_direction_derivative F d x).const_smul c
  have he : (fun t=>c • orbit F d (x:S.H) t)=orbit F d (↑(c • x):S.H) :=
    funext fun t=>by simp [orbit,map_smul]
  rw [←he]
  exact h.deriv

/-- Literal sign convention of Paper.QuantumTheory.momentum:
−i times the strong real directional derivative at zero. -/
def momentum (d : Paper.Space) : S.H →ₗ.[ℂ] S.H where
  domain := directionDomain F d
  toFun :=
    { toFun := fun x=>-Complex.I • deriv (orbit F d (x:S.H)) 0
      map_add' := fun x y=>by rw [strong_direction_derivative_add,smul_add]
      map_smul' := fun c x=>by
        rw [strong_direction_derivative_smul,smul_comm]
        rfl }

theorem momentum_apply (d : Paper.Space) (x : (momentum F d).domain) :
    momentum F d x=-Complex.I • deriv (orbit F d (x:S.H)) 0 := rfl

theorem momentum_derivative (d : Paper.Space) (x : (momentum F d).domain) :
    HasDerivAt (orbit F d (x:S.H)) (Complex.I • momentum F d x) 0 := by
  rw [momentum_apply,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  exact strong_direction_derivative F d x

/-- Antipodal average differentiated in the original direction. -/
theorem reverseAverage_deriv (d : Paper.Space) (x : S.H) :
    HasDerivAt (orbit F d (dirAverage F (-d) x)) (-(dirAverage F (-d) x-dirEdge F (-d) x)) 0 := by
  have hd : HasDerivAt (orbit F (-d) (dirAverage F (-d) x))
      (dirAverage F (-d) x-dirEdge F (-d) x) ((-id) (0:ℝ)) := by
    simpa using dirAverage_deriv F (-d) x
  have hh := hd.scomp 0 (hasDerivAt_id (0:ℝ)).neg
  have he : (fun t=>orbit F (-d) (dirAverage F (-d) x) (-t))=
      orbit F d (dirAverage F (-d) x) := funext fun t=>by
    rw [orbit,directionFlow_rev,neg_neg]
    rfl
  change HasDerivAt (fun t=>orbit F (-d) (dirAverage F (-d) x) (-t))
    ((-1:ℝ) • (dirAverage F (-d) x-dirEdge F (-d) x)) 0 at hh
  rw [he,neg_smul,one_smul] at hh
  exact hh

theorem momentum_add_i_surjective (d : Paper.Space) (y : S.H) :
    ∃ x : (momentum F d).domain,momentum F d x+Complex.I • (x:S.H)=y := by
  obtain ⟨z,hz⟩ := dirEdge_surjective F d (-Complex.I • y)
  let x : (momentum F d).domain := ⟨dirAverage F d z,⟨_,dirAverage_deriv F d z⟩⟩
  refine ⟨x,?_⟩
  rw [momentum_apply]
  change -Complex.I • deriv (orbit F d (dirAverage F d z)) 0+
    Complex.I • dirAverage F d z=y
  rw [(dirAverage_deriv F d z).deriv,smul_sub,neg_smul,neg_smul,sub_neg_eq_add]
  calc
    _ = Complex.I • dirEdge F d z := by abel
    _ = _ := by rw [hz,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem momentum_sub_i_surjective (d : Paper.Space) (y : S.H) :
    ∃ x : (momentum F d).domain,momentum F d x-Complex.I • (x:S.H)=y := by
  obtain ⟨z,hz⟩ := dirEdge_surjective F (-d) (Complex.I • y)
  let x : (momentum F d).domain := ⟨dirAverage F (-d) z,⟨_,reverseAverage_deriv F d z⟩⟩
  refine ⟨x,?_⟩
  rw [momentum_apply]
  change -Complex.I • deriv (orbit F d (dirAverage F (-d) z)) 0-
    Complex.I • dirAverage F (-d) z=y
  rw [(reverseAverage_deriv F d z).deriv,smul_neg,neg_smul,neg_neg,smul_sub]
  calc
    _ = -Complex.I • dirEdge F (-d) z := by rw [neg_smul]; abel
    _ = _ := by rw [hz,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem momentum_symmetric (d : Paper.Space) :
    (momentum F d).IsFormalAdjoint (momentum F d) := by
  intro x y
  have hd := HasDerivAt.inner ℂ (momentum_derivative F d x) (momentum_derivative F d y)
  have he : (fun t=>inner ℂ (orbit F d (x:S.H) t) (orbit F d (y:S.H) t))=
      (fun _=>inner ℂ (x:S.H) (y:S.H)) := funext fun t=>by
    exact ContinuousLinearMap.inner_map_map_of_mem_unitary (translation_unitary F (t • d)) _ _
  rw [he] at hd
  have hh := hd.deriv.symm.trans (hasDerivAt_const (0:ℝ) (inner ℂ (x:S.H) (y:S.H))).deriv
  simp only [orbit_zero,inner_smul_left,inner_smul_right,Complex.conj_I] at hh
  have hz : Complex.I*(inner ℂ (x:S.H) (momentum F d y)-
      inner ℂ (momentum F d x) (y:S.H))=0 := by linear_combination hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)).symm

/-- Both shifted operators P±i are onto. Symmetry and the actual dense
strong-derivative domain then identify the full adjoint domain. -/
theorem momentum_adjoint_eq (d : Paper.Space) : (momentum F d).adjoint=momentum F d := by
  let H := momentum F d
  have hd : Dense (H.domain : Set S.H) := directionDomain_dense F d
  have hs : H.IsFormalAdjoint H := momentum_symmetric F d
  have had : H.adjoint.IsFormalAdjoint H := LinearPMap.adjoint_isFormalAdjoint hd
  have hl : H≤H.adjoint := hs.le_adjoint hd
  have hfound (z : H.adjoint.domain) : ∃ x : H.domain,(z:S.H)=x ∧ H.adjoint z=H x := by
    obtain ⟨x,hx⟩ := momentum_add_i_surjective F d (H.adjoint z+Complex.I • (z:S.H))
    have he (v : H.domain) : inner ℂ ((z:S.H)-(x:S.H)) (H v-Complex.I • (v:S.H))=0 := by
      have hh := congrArg (fun w:S.H=>inner ℂ w (v:S.H)) hx
      simp only [inner_add_left,inner_smul_left,Complex.conj_I] at hh
      rw [inner_sub_left,inner_sub_right,inner_sub_right,←had z v,←hs x v,inner_smul_right,inner_smul_right]
      linear_combination -hh
    obtain ⟨v,hv⟩ := momentum_sub_i_surjective F d ((z:S.H)-(x:S.H))
    have hzero := he v
    rw [hv] at hzero
    have hxz : (z:S.H)=(x:S.H) := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    have hh : H.adjoint z=H x := by
      rw [hxz] at hx
      exact (add_right_cancel hx).symm
    exact ⟨x,hxz,hh⟩
  apply le_antisymm _ hl
  constructor
  · intro z hz
    obtain ⟨x,hx,_⟩ := hfound ⟨z,hz⟩
    change z=(x:S.H) at hx
    rw [hx]
    exact x.property
  · intro z y hzy
    obtain ⟨x,hx,hh⟩ := hfound z
    have he : x=y := Subtype.ext (hx.symm.trans hzy)
    exact hh.trans (congrArg H he)

theorem momentum_selfAdjoint (d : Paper.Space) : IsSelfAdjoint (momentum F d) :=
  LinearPMap.isSelfAdjoint_def.mpr (momentum_adjoint_eq F d)

theorem momentum_closed (d : Paper.Space) : (momentum F d).IsClosed :=
  (momentum_selfAdjoint F d).isClosed

end Step19Prep.Spacetime
