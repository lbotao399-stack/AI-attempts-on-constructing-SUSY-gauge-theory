import TargetReconstruction.Rotation.SplitSwap

/-! Extending the point spectral representation to unordered words. -/

namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


private def pool (o : Ops V) (G : Points V) :=
  Submodule.span ℂ (Set.range fun w : {w : Dots V // Below w} => probe o G w.val)

private def ready (o : Ops V) (G : Points V) (s : List ℝ) :=
  ∀ w : Dots V, (w.map fun e => e.2 3) = s → Past' w → probe o G w ∈ pool o G

private lemma perm (ha : RightAngles o G) {a b : List ℝ} (h : a.Perm b) :
    ∀ s, ready o G (s ++ b) → ready o G (s ++ a) := by
  induction h with
  | nil => exact fun _ e => e
  | cons x _ ih =>
    intro s
    simpa using ih (s ++ [x])
  | trans _ _ u v => exact fun s h => u s (v s h)
  | swap x y t =>
    intro s u w e hw
    obtain ⟨l,r,rfl,el,er⟩ := List.map_eq_append_iff.mp e
    obtain ⟨⟨a,z⟩,r,rfl,rfl,er2⟩ := List.map_eq_cons_iff.mp er
    obtain ⟨⟨b,d⟩,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp er2
    have h (c f : V) : Past' (l ++ (c,z) :: (f,d) :: r) := by
      simpa only [Past', List.map_append,List.map_cons,List.forall_mem_append,List.forall_mem_cons] using hw
    have one (c f : V) {p q} (hc : grade c o p) (hf : grade f o q) :
        probe o G (l ++ (c,z) :: (f,d) :: r) ∈ pool o G := by
      rw [probeSwap ha _ _ _ _ _ _ (h c f) hc hf]
      apply Submodule.smul_mem
      refine u _ (by simp [el]) ⟨?_,?_⟩
      · exact ((List.Perm.swap _ _ _).append_left _ |>.map (fun e : V × Space => e.2 3)).nodup_iff.mp (h c f).1
      · simpa only [List.forall_mem_append, List.forall_mem_cons, and_left_comm,and_comm,and_assoc] using (h c f).2
    have two (c : V) {p} (hc : grade c o p) :
        probe o G (l ++ (c,z) :: (b,d) :: r) ∈ pool o G := by
      obtain ⟨f,g,hf,hg,eb⟩ := parts o b
      rw [eb, show l ++ (c,z) :: (f+g,d) :: r = (l ++ [(c,z)]) ++ (f+g,d) :: r by simp, probeAdd]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      exact Submodule.add_mem _ (one c f hc hf) (one c g hc hg)
    obtain ⟨c,f,hc,hf,ea⟩ := parts o a
    rw [ea, probeAdd]
    exact Submodule.add_mem _ (two c hc) (two f hf)

private lemma member (ha : RightAngles o G) {w : Dots V} (hw : Past' w) :
    probe o G w ∈ pool o G := by
  let s := w.map fun e => e.2 3
  let le := fun a b : ℝ => decide (b ≤ a)
  have u : (s.mergeSort le).Pairwise (fun a b => b ≤ a) := by
    simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
      (by simp [le]; exact fun _ _ _ h g => g.trans h)
      (by simp [le]; exact fun a b => le_total b a) s
  have h : ready o G (s.mergeSort le) := by
    intro v ev hv
    have hv' : Below v := by
      refine ⟨?_,hv.2⟩
      rw [← ev] at u
      exact List.pairwise_map.mp ((u.and hv.1).imp fun h => h.1.lt_of_ne (Ne.symm h.2))
    exact Submodule.subset_span ⟨⟨v,hv'⟩,rfl⟩
  exact perm ha (List.mergeSort_perm s le).symm [] h w rfl hw

def kernel (o : Ops V) (G : Points V) (w v : Dots V) (a : Space) :=
  dots G (mirrored o w ++ pushed (flip a) v)

@[simp] lemma push_push (x y : Space) (w : Dots V) :
    pushed x (pushed y w) = pushed (y+x) w := by simp [pushed, List.map_map, Function.comp_def, add_assoc]

@[simp] lemma push_zero (w : Dots V) : pushed 0 w = w := by simp [pushed]

lemma push_app (x : Space) (w v : Dots V) :
    pushed x (w ++ v) = pushed x w ++ pushed x v := List.map_append

lemma mirror_push (o : Ops V) (x : Space) (w : Dots V) :
    mirrored o (pushed x w) = pushed (flip x) (mirrored o w) := by
  simp [mirrored, pushed, List.map_map, Function.comp_def]

lemma shift (ha : RightAngles o G) {w v : Dots V} (hw : Past' w) (hv : Past' v) {a : Space}
    (h : 0 ≤ a 3) : kernel o G w v a = dots G (mirrored o (pushed (-a) w) ++ v) := by
  unfold kernel
  rw [← translate ha (separated hw (hv.push (a := flip a) (by simpa))) (-flip a),
    push_app, push_push, add_neg_cancel, push_zero, mirror_push, Cone.flip_neg]

def HasRep (f : Space → ℂ) :=
  ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
    ∀ a : Space, 0 ≤ a 3 → f a = ∫ q, weight 3 (a 3) a q ∂m

def cross {ι : Type} (o : Ops V) (G : Points V) (s : Finset ι) (w : ι → Dots V)
    (c d : ι → ℂ) (a : Space) :=
  ∑ i ∈ s, ∑ j ∈ s, conj (c i) * d j * kernel o G (w i) (w j) a

lemma unordered (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    {ι : Type} (s : Finset ι) (w : ι → Dots V) (hw : ∀ i ∈ s, Past' (w i)) (c : ι → ℂ) :
    HasRep (cross o G s w c c) := by
  classical
  have hm : (∑ i ∈ s, c i • probe o G (w i)) ∈ pool o G :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (member ha (hw i hi))
  obtain ⟨d,hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let e := d.support.equivFin.symm
  let v := fun i => (e i).val.val
  let b := fun i => d (e i).val
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp] at hd
  change (∑ i, b i • probe o G (v i)) = _ at hd
  have hv (i) : Past' (v i) := by
    have a : Below (v i) := (e i).val.property
    exact ⟨List.pairwise_map.mpr (a.1.imp fun l => l.ne'), a.2⟩
  obtain ⟨m,hm,hs,he⟩ := h V o G ha hc _ b v (fun i => (e i).val.property)
  refine ⟨m,hm,hs,fun a ha' => ?_⟩
  have left (r : Dots V) (hr : Past' r) :
      ∑ i, conj (b i) * kernel o G (v i) r a = ∑ i ∈ s, conj (c i) * kernel o G (w i) r a := by
    have eq := congrArg (fun f => conj (f ⟨_,hr.push (a := flip a) (by simpa)⟩).2) hd
    simpa [Finset.sum_apply, probe, kernel, Prod.snd_sum] using eq
  have right (r : Dots V) (hr : Past' r) :
      ∑ i, b i * kernel o G r (v i) a = ∑ i ∈ s, c i * kernel o G r (w i) a := by
    have eq := congrArg (fun f => (f ⟨_,hr.push (a := -a) (by simpa)⟩).1) hd
    simp [Finset.sum_apply, probe, Prod.fst_sum] at eq
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => congrArg (b i * ·) (shift ha hr (hv i) ha'))) ?_
    exact eq.trans (Finset.sum_congr rfl (fun i hi => congrArg (c i * ·) (shift ha hr (hw i hi) ha').symm))
  rw [← he a ha']
  change cross o G s w c c a = cross o G Finset.univ v b b a
  unfold cross
  simp only [mul_assoc, ← Finset.mul_sum]
  simp_rw [right _ (hv _)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simpa only [Finset.mul_sum, mul_left_comm (c j)] using congrArg (c j * ·) (left _ (hw j hj)).symm

end
end TargetReconstruction.Rotation.Split
