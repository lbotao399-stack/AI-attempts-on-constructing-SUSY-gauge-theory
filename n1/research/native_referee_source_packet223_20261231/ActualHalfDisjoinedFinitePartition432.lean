import ActualHalfDisjoinedSmallWordContinuity432

/-! Exact finite support-contained partitions for arbitrary compact
words, BEFORE points. A cutoff equal to one on a finite union of
inner balls is supported in the corresponding disjoint outer union.
This gives one literal multilinear W read on all partition pieces
and their small translations, not a new expectation. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper Metric TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain TargetReconstruction.Words
open scoped Topology ContDiff SchwartzMap ComplexConjugate BigOperators
noncomputable section

/-- The finite union cutoff, by the polynomial 1-product(1-b_j). -/
theorem finiteBallCutoff {I : Type} [DecidableEq I] (A : Finset I)
    (y : I→Space) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ T : Test→ₗ[ℂ] Test,
      (∀ f,tsupport (T f)⊆⋃ j∈A,closedBall (y j) ρ) ∧
      ∀ f,tsupport f⊆⋃ j∈A,closedBall (y j) (ρ/2)→T f=f := by
  let b (j : I) : ContDiffBump (y j) := ⟨ρ/2,ρ,by positivity,by linarith⟩
  let χ (x : Space) : ℂ := 1-∏ j∈A,(1-(b j x:ℂ))
  let K := ⋃ j∈A,closedBall (y j) ρ
  have hcompact : IsCompact K := A.isCompact_biUnion fun j _=>isCompact_closedBall _ _
  have hsmoothTerm (j : I) : ContDiff ℝ ∞ (fun x : Space=>1-(b j x:ℂ)) :=
    contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (b j).contDiff)
  have hsmoothProd (s : Finset I) : ContDiff ℝ ∞ (fun x : Space=>∏ j∈s,(1-(b j x:ℂ))) := by
    induction s using Finset.induction_on with
    | empty=>simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space=>(1:ℂ)))
    | insert j s hj ih=>
      simpa only [Finset.prod_insert hj] using (hsmoothTerm j).mul ih
  have hsmooth : ContDiff ℝ ∞ χ := contDiff_const.sub (hsmoothProd A)
  have hχzero (x : Space) (hx : x∉K) : χ x=0 := by
    have hz (j : I) (hj : j∈A) : b j x=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxj
      apply hx
      exact Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2 ⟨hj,by simpa [(b j).tsupport_eq] using hxj⟩⟩
    have hp : (∏ j∈A,(1-(b j x:ℂ)))=1 :=
      Finset.prod_eq_one fun j hj=>by simp [hz j hj]
    simp [χ,hp]
  have hχone (x : Space) (hx : x∈⋃ j∈A,closedBall (y j) (ρ/2)) : χ x=1 := by
    have hx' : ∃ j∈A,x∈closedBall (y j) (ρ/2) := by
      simpa only [Set.mem_iUnion,exists_prop] using hx
    obtain ⟨j,hj,hxj⟩ := hx'
    have hbj : b j x=1 := (b j).one_of_mem_closedBall hxj
    have hp : (∏ j∈A,(1-(b j x:ℂ)))=0 := Finset.prod_eq_zero hj (by simp [hbj])
    simp [χ,hp]
  let F (f : Test) (x : Space) := χ x*f x
  have hs (f : Test) : tsupport (F f)⊆K := by
    refine closure_minimal ?_ hcompact.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [F,hχzero x hn])
  have hc (f : Test) : HasCompactSupport (F f) :=
    hcompact.of_isClosed_subset (isClosed_tsupport _) (hs f)
  have hd (f : Test) : ContDiff ℝ ∞ (F f) := hsmooth.mul (f.smooth ⊤)
  let T : Test→ₗ[ℂ] Test :=
    { toFun := fun f=>(hc f).toSchwartzMap (hd f)
      map_add' := by intro f g; ext1 x; change F (f+g) x=F f x+F g x; simp [F,mul_add]
      map_smul' := by intro c f; ext1 x; change F (c•f) x=c*F f x; simp [F,mul_left_comm] }
  refine ⟨T,hs,fun f hf=>?_⟩
  ext1 x
  change χ x*f x=f x
  by_cases hx : f x=0
  · simp [hx]
  · simp [hχone x (hf (subset_tsupport _ hx))]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V→ℂ}

/-- Generalize literal Words.Local.disjoined from a ball to each
fixed compact outer union. -/
theorem disjoined_sets {k : ℕ} (v : Fin k→V) (K : Fin k→Set Space)
    (hc : ∀ i,IsCompact (K i)) (hsep : ∀ i j,i≠j→Disjoint (K i) (K j))
    (g : Fin k→Test) (hg : ∀ i,tsupport (g i)⊆K i) :
    Disjoined (word v g) := by
  constructor
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact (hc i).of_isClosed_subset (isClosed_tsupport _) (hg i)
  · exact List.pairwise_ofFn.mpr fun i j hij=>(hsep i j hij.ne).mono (hg i) (hg j)

/-- Actual W multilinearity on a fixed disjoint compact envelope,
extending the exact pinned Local.multilinear proof. -/
theorem multilinear_sets {k : ℕ} (law : SmearedLaws W) (v : Fin k→V)
    (K : Fin k→Set Space) (hc : ∀ i,IsCompact (K i))
    (hsep : ∀ i j,i≠j→Disjoint (K i) (K j))
    (T : Fin k→Test→ₗ[ℂ] Test) (hT : ∀ j f,tsupport (T j f)⊆K j) :
    ∃ L : MultilinearMap ℂ (fun _ : Fin k=>Test) ℂ,
      ∀ g,L g=W (word v fun j=>T j (g j)) := by
  let F (g : Fin k→Test) := W (word v fun j=>T j (g j))
  have lin : ∀ [DecidableEq (Fin k)] (g : Fin k→Test) (i : Fin k) (c : ℂ) (f f' : Test),
      F (Function.update g i (c•f+f'))=c*F (Function.update g i f)+F (Function.update g i f') := by
    let d : DecidableEq (Fin k) := inferInstance
    intro inst g i c f f'
    cases Subsingleton.elim d inst
    obtain ⟨u,u',hu⟩ := Local.split_word v T g i
    have hd (a : Test) : Disjoined (u++(v i,T i a)::u') := by
      rw [←hu a]
      exact disjoined_sets v K hc hsep _ (fun j=>hT j _)
    unfold F
    rw [hu,hu,hu,map_add,map_smul]
    exact law.linear_test u u' c (v i) _ _ (hd f) (hd f')
  refine ⟨⟨F,?_,?_⟩,fun _=>rfl⟩
  · intro inst g i f f'
    simpa using lin g i 1 f f'
  · intro inst g i c f
    have e := lin g i 1 0 0
    have h0 : F (Function.update g i 0)=0 := by simpa using e
    simpa [h0] using lin g i c f 0

/-- Switch the center of a small coordinate cube to an actual
support point. In four dimensions the double coordinate radius and
the Euclidean factor two together cost exactly four. -/
theorem witnessBall {g : Test} {c y : Space} {a ρ : ℝ}
    (ha : 0<a) (haρ : a≤ρ/16)
    (h : ∀ x∈tsupport g,∀ μ,|x μ-c μ|≤a)
    (hy : y∈tsupport g) :
    tsupport g⊆closedBall y (ρ/4) := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  have hρ : 0<ρ := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤ρ/4)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord (μ : Fin 4) : |(x-y) μ|≤2*a := by
    rw [PiLp.sub_apply]
    have hp := abs_sub_le (x μ) (c μ) (y μ)
    rw [abs_sub_comm (c μ) (y μ)] at hp
    linarith [h x hx μ,h y hy μ]
  calc
    ∑ μ : Fin 4,((x-y) μ)^2 ≤ ∑ μ : Fin 4,(2*a)^2 := by
      apply Finset.sum_le_sum
      intro μ _
      have hq := (sq_le_sq₀ (abs_nonneg ((x-y) μ)) (by positivity : 0≤2*a)).mpr (hcoord μ)
      simpa [sq_abs] using hq
    _ =16*a^2 := by norm_num [Fin.sum_univ_four] <;> ring
    _ ≤ (ρ/4)^2 := by nlinarith

/-- The exact same translated small test lies in the inner ball
as long as the actual shift is at most ρ/4. -/
theorem shiftedInnerBall {f : Test} {y a : Space} {ρ : ℝ}
    (hs : tsupport f⊆closedBall y (ρ/4)) (ha : ‖a‖≤ρ/4) :
    tsupport (shift a f)⊆closedBall y (ρ/2) := by
  intro x hx
  have h := mem_closedBall.mp (hs (shift_supp hx))
  rw [dist_eq_norm] at h ⊢
  have hh := norm_add_le ((x-a)-y) a
  have he : (x-a)-y+a=x-y := by abel
  rw [he] at hh
  linarith

end
end TargetReconstruction.Periodic.Chain.Broad
#print axioms TargetReconstruction.Periodic.Chain.Broad.finiteBallCutoff
#print axioms TargetReconstruction.Periodic.Chain.Broad.multilinear_sets
#print axioms TargetReconstruction.Periodic.Chain.Broad.witnessBall
