import XuGap.PathVelocity

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PathC1.pull {Y : Type*} [TopologicalSpace Y] {g : Y → X} {f : ℝ × X → E}
    {q : ℝ × Y} (hf : PathC1 f (q.1,g q.2)) (hg : ContinuousAt g q.2) :
    PathC1 (fun z : ℝ × Y => f (z.1,g z.2)) q := by
  have hc : ContinuousAt (fun z : ℝ × Y => (z.1,g z.2)) q :=
    continuousAt_fst.prodMk_nhds (hg.comp continuousAt_snd)
  exact pathC1_of_near (ContinuousAt.comp (f := fun z : ℝ × Y => (z.1,g z.2)) hf.value hc)
    (ContinuousAt.comp (f := fun z : ℝ × Y => (z.1,g z.2)) hf.speed hc) (hc.eventually hf.along)

theorem pathC1_sum {ι : Type*} (s : Finset ι) {A : ι → ℝ × X → E}
    (h : ∀ i ∈ s, PathC1 (A i) p) : PathC1 (fun q => ∑ i ∈ s, A i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pathC1_const (p := p) (0 : E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pathC1_prod {ι R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    (s : Finset ι) {A : ι → ℝ × X → R}
    (h : ∀ i ∈ s, PathC1 (A i) p) : PathC1 (fun q => ∏ i ∈ s, A i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pathC1_const (p := p) (1 : R))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pathC1_ite (b : Prop) [Decidable b] {f g : ℝ × X → E}
    (hf : PathC1 f p) (hg : PathC1 g p) :
    PathC1 (fun q => if b then f q else g q) p := by
  split_ifs <;> assumption

theorem pathC1_pow {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {f : ℝ × X → R} (hf : PathC1 f p) (n : ℕ) :
    PathC1 (fun z => f z ^ n) p := by
  induction n with
  | zero => simpa using (pathC1_const (p := p) (1 : R))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem pathSpeed_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : ℝ × X → R} (hf : PathC1 f p) (hg : PathC1 g p) :
    pathSpeed (fun z => f z * g z) p =
      pathSpeed f p * g p + f p * pathSpeed g p :=
  (hf.at_point.mul hg.at_point).deriv

omit [TopologicalSpace X] in
theorem pathSpeed_static {f : X → E} :
    pathSpeed (fun z => f z.2) p = 0 :=
  (hasDerivAt_const p.1 (f p.2)).deriv

omit [TopologicalSpace X] in
theorem pathSpeed_const (v : E) :
    pathSpeed (fun _ => v) p = 0 := (hasDerivAt_const p.1 v).deriv

end XuGap

#print axioms XuGap.PathC1.pull
#print axioms XuGap.pathC1_sum
#print axioms XuGap.pathC1_prod
#print axioms XuGap.pathC1_ite
#print axioms XuGap.pathC1_pow
#print axioms XuGap.pathSpeed_mul
#print axioms XuGap.pathSpeed_static
#print axioms XuGap.pathSpeed_const
