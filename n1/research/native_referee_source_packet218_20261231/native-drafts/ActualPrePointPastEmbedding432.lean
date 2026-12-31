import ActualPrePointOSCore432

/-! The strict timed Past carrier embeds in the broad disjoined-half
carrier before any cone/point construction. Surjectivity is deferred
to the independent post-point approximation of actual half words.
In particular there is no illicit use of time-diagonal truncation of
a distribution prior to the broad point-kernel theorem. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped InnerProductSpace BigOperators
noncomputable section
variable {V Ht Hb : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup Ht] [InnerProductSpace ℂ Ht] [CompleteSpace Ht]
  [NormedAddCommGroup Hb] [InnerProductSpace ℂ Hb] [CompleteSpace Hb]

theorem actualPastWordEmbedding
    (timed : (PastWord (V:=V)→₀ℂ)→ₗ[ℂ] Ht)
    (broad : Word V→Hb)
    (dense : DenseRange timed)
    (same : ∀ u v : PastWord (V:=V),
      ⟪timed (.single u 1),timed (.single v 1)⟫_ℂ =
        ⟪broad u.val,broad v.val⟫_ℂ) :
    ∃ J : Ht→ₗᵢ[ℂ] Hb,∀ w : PastWord (V:=V),
      J (timed (.single w 1))=broad w.val := by
  let read : (PastWord (V:=V)→₀ℂ)→ₗ[ℂ] Hb :=
    Finsupp.linearCombination ℂ fun w=>broad w.val
  have hsame (x y : PastWord (V:=V)→₀ℂ) :
      ⟪timed x,timed y⟫_ℂ=⟪read x,read y⟫_ℂ := by
    have htimed : Finsupp.linearCombination ℂ
        (fun w : PastWord (V:=V)=>timed (.single w 1))=timed := by
      apply Finsupp.lhom_ext
      intro w c
      rw [Finsupp.linearCombination_single,←map_smul,Finsupp.smul_single_one]
    rw [←htimed]
    simp only [read,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,
      inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [same]
  have hn (x : PastWord (V:=V)→₀ℂ) : ‖read x‖=‖timed x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner,norm_sq_eq_re_inner,hsame]
  let U : Ht→L[ℂ] Hb := read.extendOfNorm timed
  have hb (x : PastWord (V:=V)→₀ℂ) : ‖read x‖≤1*‖timed x‖ := by rw [one_mul,hn]
  have hU (x : PastWord (V:=V)→₀ℂ) : U (timed x)=read x :=
    LinearMap.extendOfNorm_eq dense ⟨1,hb⟩ x
  have hnorm : (fun x : Ht=>‖U x‖)=(fun x : Ht=>‖x‖) :=
    dense.equalizer U.continuous.norm continuous_norm (by
      funext x
      simpa only [Function.comp_apply,hU] using hn x)
  let J : Ht→ₗᵢ[ℂ] Hb :=
    { toLinearMap := U.toLinearMap
      norm_map' := congrFun hnorm }
  refine ⟨J,?_⟩
  intro w
  simpa only [J,read,Finsupp.linearCombination_single,one_smul] using hU (.single w 1)

/-- The post-point source provides finite actual timed approximants to
each disjoined word. Closedness of the image, plus density of the broad
OS completion, proves ONTO only then. -/
theorem actualPastEmbeddingOnto
    (timed : (PastWord (V:=V)→₀ℂ)→ₗ[ℂ] Ht)
    (B : Word V→Prop)
    (broad : Word V→Hb)
    (denseBroad : DenseRange
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // B w}=>broad w.val)))
    (J : Ht→ₗᵢ[ℂ] Hb)
    (hJ : ∀ w : PastWord (V:=V),J (timed (.single w 1))=broad w.val)
    (approx : ∀ w, B w→∀ ε>0,∃ x : Ht,dist (J x) (broad w)<ε) :
    Function.Surjective J := by
  have hc : IsClosed (Set.range J) :=
    J.isometry.antilipschitz.isClosed_range J.isometry.uniformContinuous
  have hm (w : Word V) (hw : B w) : broad w∈Set.range J := by
    rw [←hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x,hx⟩ := approx w hw ε hε
    exact ⟨J x,⟨x,rfl⟩,by rw [dist_comm]; exact hx⟩
  have hspan : Set.range
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // B w}=>broad w.val))
      ⊆ Set.range J := by
    rintro _ ⟨x,rfl⟩
    classical
    choose pre hpre using fun w : {w : Word V // B w}=>hm w.val w.2
    refine ⟨x.sum fun w c=>c•pre w,?_⟩
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hpre]
  intro y
  have hy := denseBroad.closure_range
  have hj : y∈closure (Set.range J) :=
    closure_mono hspan (by rw [hy]; trivial)
  rw [hc.closure_eq] at hj
  exact hj
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPastWordEmbedding
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPastEmbeddingOnto
