import ChargeLimit.Representation

/-! Vacuum uniqueness as a finite approximation test on scalars.
No assumption of pointwise clustering at spacelike infinity is made. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS

def differences : Submodule ℂ Formal :=
  Submodule.span ℂ {d | ∃ (a : X) (u : Formal), d = motion a 1 u - u}

def center (K : MatrixEntry) (v : Formal) := v - gram K (ket []) v • ket []

def Ergodic (K : MatrixEntry) : Prop :=
  ∀ (v : Formal) (ε : ℝ), 0 < ε → ∃ d ∈ differences,
    (gram K (center K v - d) (center K v - d)).re < ε^2

namespace Space
variable {K : MatrixEntry} (R : Space K)

def moved : Submodule ℂ R.H := differences.map R.embed

lemma approx_iff (v : Formal) : R.embed v ∈ R.moved.topologicalClosure ↔
    ∀ ε : ℝ, 0 < ε → ∃ d ∈ differences, (gram K (v-d) (v-d)).re < ε^2 := by
  change R.embed v ∈ closure (R.moved : Set R.H) ↔ _
  rw [Metric.mem_closure_iff]
  have he (d : Formal) (ε : ℝ) (hε : 0 < ε) :
      dist (R.embed v) (R.embed d) < ε ↔ (gram K (v-d) (v-d)).re < ε^2 := by
    have hg : (gram K (v-d) (v-d)).re = ‖R.embed (v-d)‖^2 :=
      (congrArg Complex.re (R.pairing _ _).symm).trans (inner_self_eq_norm_sq (𝕜:=ℂ) _)
    rw [hg,dist_eq_norm,← map_sub,sq_lt_sq₀ (norm_nonneg _) hε.le]
  refine forall_congr' fun ε => forall_congr' fun hε => ⟨?_,?_⟩
  · rintro ⟨_,⟨d,hd,rfl⟩,hh⟩
    exact ⟨d,hd,(he _ _ hε).mp hh⟩
  · rintro ⟨d,hd,hh⟩
    exact ⟨_,⟨d,hd,rfl⟩,(he _ _ hε).mpr hh⟩

lemma fixed_iff (h : Invariant K) (x : R.H) :
    x ∈ R.movedᗮ ↔ ∀ a, R.U h a 1 x = x := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx a
    apply (R.U h a 1).eq_symm_apply.mp
    apply R.dense.eq_of_inner_right ℂ
    intro u
    have hu : motion a 1 u - u ∈ differences := Submodule.subset_span ⟨a,u,rfl⟩
    have he := hx _ ⟨_,hu,rfl⟩
    rw [map_sub,← U_embed R h,inner_sub_left,sub_eq_zero,LinearIsometryEquiv.inner_map_eq_flip] at he
    exact he.symm
  · rintro hx _ ⟨u,hu,rfl⟩
    induction hu using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨a,v,rfl⟩ := hd
      rw [map_sub,← U_embed R h,inner_sub_left,sub_eq_zero]
      exact (congrArg (fun y => ⟪R.U h a 1 (R.embed v),y⟫_ℂ) (hx a).symm).trans
        ((R.U h a 1).inner_map_map _ _)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add,inner_add_left,hu,hv,add_zero]
    | smul z u _ hu => rw [map_smul,inner_smul_left,hu,mul_zero]

lemma orthogonal_center (hu : K [] [] = 1) (v : Formal) :
    ⟪R.embed (ket []),R.embed (center K v)⟫_ℂ = 0 := by
  rw [center,map_sub,map_smul,inner_sub_right,inner_smul_right,R.pairing,R.pairing,
    gram_ket,hu,mul_one,sub_self]

theorem unique_iff (h : Invariant K) (hu : K [] [] = 1) : Ergodic K ↔
    ∀ x, (∀ a, R.U h a 1 x = x) → ∃ z : ℂ, x = z • R.embed (ket []) := by
  constructor
  · intro he x hx
    refine ⟨⟪R.embed (ket []),x⟫_ℂ, R.dense.eq_of_inner_right ℂ ?_⟩
    intro v
    have hm := (R.approx_iff (center K v)).mpr (he v)
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal] at hm
    have hc := inner_eq_zero_symm.mp (hm x ((R.fixed_iff h x).mpr hx))
    rw [center,map_sub,map_smul,inner_sub_left,inner_smul_left,← R.pairing,inner_conj_symm,
      sub_eq_zero] at hc
    rw [hc,inner_smul_right,mul_comm]
  · intro huq v
    apply (R.approx_iff _).mp
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨z,rfl⟩ := huq x ((R.fixed_iff h x).mp hx)
    rw [inner_smul_left,orthogonal_center R hu,mul_zero]

end Space
end ChargeLimit.GNS
