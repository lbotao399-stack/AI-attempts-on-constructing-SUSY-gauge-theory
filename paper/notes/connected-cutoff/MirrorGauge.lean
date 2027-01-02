import MirrorFace
import TraceLaw
import GramEvolution

/-! # Partition of fine oriented links at the two time reflection planes

Spatial edges at time 0 or N are fixed. Temporal edges are based at their
lower endpoint, so reflection of a temporal edge reverses its orientation.
-/
namespace Paper.Reflection
noncomputable section
variable {N : ℕ+}

abbrev FineEdge (N : ℕ+) := Lattice (N*2) × Fin 4

def positiveEdges (N : ℕ+) : Finset (FineEdge N) :=
  Finset.univ.filter fun e => if e.2 = 3 then (e.1 3).val < N.val
    else 0 < (e.1 3).val ∧ (e.1 3).val < N.val

def negativeEdges (N : ℕ+) : Finset (FineEdge N) :=
  Finset.univ.filter fun e => if e.2 = 3 then N.val ≤ (e.1 3).val
    else N.val < (e.1 3).val

def boundaryEdges (N : ℕ+) : Finset (FineEdge N) :=
  Finset.univ.filter fun e => e.2 ≠ 3 ∧ ((e.1 3).val = 0 ∨ (e.1 3).val = N.val)

def edgeMirror (e : FineEdge N) : FineEdge N :=
  (if e.2 = 3 then fineMirror (e.1 + unitStep 3) else fineMirror e.1, e.2)

@[simp] theorem mem_positiveEdges (e : FineEdge N) :
    e ∈ positiveEdges N ↔ if e.2 = 3 then (e.1 3).val < N.val
      else 0 < (e.1 3).val ∧ (e.1 3).val < N.val := by simp [positiveEdges]

@[simp] theorem mem_negativeEdges (e : FineEdge N) :
    e ∈ negativeEdges N ↔ if e.2 = 3 then N.val ≤ (e.1 3).val
      else N.val < (e.1 3).val := by simp [negativeEdges]

@[simp] theorem mem_boundaryEdges (e : FineEdge N) :
    e ∈ boundaryEdges N ↔ e.2 ≠ 3 ∧ ((e.1 3).val = 0 ∨ (e.1 3).val = N.val) := by
  simp [boundaryEdges]

theorem edge_partition (N : ℕ+) :
    boundaryEdges N ∪ positiveEdges N ∪ negativeEdges N = Finset.univ ∧
    Disjoint (boundaryEdges N) (positiveEdges N) ∧
    Disjoint (boundaryEdges N ∪ positiveEdges N) (negativeEdges N) := by
  refine ⟨?_,?_,?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true,
      mem_boundaryEdges, mem_positiveEdges, mem_negativeEdges]
    by_cases h : e.2 = 3
    · rw [if_pos h,if_pos h]
      rcases lt_or_ge (e.1 3).val N.val with ht | ht
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ht
    · rw [if_neg h,if_neg h]
      by_cases hgt : N.val < (e.1 3).val
      · exact Or.inr hgt
      by_cases he : (e.1 3).val = 0 ∨ (e.1 3).val = N.val
      · exact Or.inl (Or.inl ⟨h,he⟩)
      exact Or.inl (Or.inr (by omega))
  · refine Finset.disjoint_left.mpr fun e hb hp => ?_
    rw [mem_boundaryEdges] at hb
    rw [mem_positiveEdges,if_neg hb.1] at hp
    omega
  · refine Finset.disjoint_left.mpr fun e hp hn => ?_
    rw [Finset.mem_union,mem_boundaryEdges,mem_positiveEdges] at hp
    rw [mem_negativeEdges] at hn
    by_cases h : e.2 = 3
    · rw [if_pos h] at hp hn
      rcases hp with ⟨he,_⟩ | hp
      · exact he h
      · exact (not_lt.mpr hn) hp
    · rw [if_neg h] at hp hn
      rcases hp with ⟨_,he⟩ | hp <;> omega

@[simp] theorem edgeMirror_twice (e : FineEdge N) : edgeMirror (edgeMirror e) = e := by
  rcases e with ⟨x,i⟩
  by_cases h : i = 3
  · subst i
    simp only [edgeMirror,if_true,fineMirror_step_time,sub_add_cancel,fineMirror_twice]
  · simp only [edgeMirror,if_neg h,fineMirror_twice]

theorem mirrorFineLinks_edge (U : GaugeField (N*2)) (e : FineEdge N) :
    mirrorFineLinks U e = if e.2 = 3 then (U (edgeMirror e))⁻¹ else U (edgeMirror e) := by
  rcases e with ⟨x,i⟩
  by_cases h : i = 3 <;> simp [mirrorFineLinks,edgeMirror,h]

theorem fineMirror_step_val (x : Lattice (N*2)) :
    (fineMirror (x + unitStep 3) 3).val = N.val*2-1-(x 3).val := by
  have h (M : ℕ+) (z : ZMod M.val) : -(z+1) = -1-z := by abel
  change _ = (N*2 : ℕ+).val - 1 - (x 3).val
  rw [← coarseMirror_val (N:=N*2) x]
  simp only [fineMirror,coarseMirror,if_true,Pi.add_apply,unitStep,Pi.single_eq_same]
  rw [h (N*2)]

theorem fineMirror_val (x : Lattice (N*2)) :
    (fineMirror x 3).val = if (x 3).val=0 then 0 else N.val*2-(x 3).val := by
  have aux {n : ℕ} [NeZero n] (t : ZMod n) :
      (-t).val = if t.val=0 then 0 else n - t.val := by
    by_cases h : t.val=0
    · rw [if_pos h,(ZMod.val_eq_zero t).mp h,neg_zero,ZMod.val_zero]
    · haveI : NeZero t := ⟨fun g => h ((ZMod.val_eq_zero t).mpr g)⟩
      rw [if_neg h,ZMod.val_neg_of_ne_zero]
  simp only [fineMirror,if_true]
  exact aux (x 3)

theorem mem_positiveEdges_mirror (e : FineEdge N) :
    e ∈ positiveEdges N ↔ edgeMirror e ∈ negativeEdges N := by
  rcases e with ⟨x,i⟩
  by_cases h : i = 3
  · subst i
    simp only [mem_positiveEdges,mem_negativeEdges,edgeMirror,if_true,fineMirror_step_val]
    have hN := N.pos
    omega
  · simp only [mem_positiveEdges,mem_negativeEdges,edgeMirror,if_neg h,fineMirror_val]
    split_ifs <;> omega

theorem edgeMirror_boundary (e : FineEdge N) (h : e ∈ boundaryEdges N) :
    edgeMirror e = e := by
  rw [mem_boundaryEdges] at h
  have h3 : fineMirror e.1 3 = e.1 3 := by
    apply ZMod.val_injective
    rw [fineMirror_val]
    split_ifs <;> omega
  refine Prod.ext ?_ rfl
  simp only [edgeMirror,if_neg h.1]
  funext i
  by_cases hi : i = 3
  · subst i
    exact h3
  · simp only [fineMirror,if_neg hi]

theorem mirrorFineLinks_boundary (U : GaugeField (N*2)) (e : FineEdge N)
    (h : e ∈ boundaryEdges N) : mirrorFineLinks U e = U e := by
  rw [mirrorFineLinks_edge,if_neg ((mem_boundaryEdges e).mp h).1,edgeMirror_boundary e h]

end
end Paper.Reflection

/-! # Factorization of the Wilson plaquette index set

For i < j a face is temporal precisely for j = 3. Its j-edge therefore
determines the half in which the face lies. All ordered pairs i,j are kept,
as in the original Wilson product with factors 1 for i ≥ j.
-/
namespace Paper.Reflection
noncomputable section
variable {N : ℕ+}

abbrev FineFace (N : ℕ+) := Lattice (N*2) × Fin 4 × Fin 4

def faceEdge (p : FineFace N) : FineEdge N := (p.1,p.2.2)

def positiveFaces (N : ℕ+) : Finset (FineFace N) :=
  Finset.univ.filter fun p => faceEdge p ∈ positiveEdges N

def negativeFaces (N : ℕ+) : Finset (FineFace N) :=
  Finset.univ.filter fun p => faceEdge p ∈ negativeEdges N

def boundaryFaces (N : ℕ+) : Finset (FineFace N) :=
  Finset.univ.filter fun p => faceEdge p ∈ boundaryEdges N

def faceMirror (p : FineFace N) : FineFace N := ((edgeMirror (faceEdge p)).1,p.2)

@[simp] theorem mem_positiveFaces (p : FineFace N) :
    p ∈ positiveFaces N ↔ faceEdge p ∈ positiveEdges N := by simp [positiveFaces]

@[simp] theorem mem_negativeFaces (p : FineFace N) :
    p ∈ negativeFaces N ↔ faceEdge p ∈ negativeEdges N := by simp [negativeFaces]

@[simp] theorem mem_boundaryFaces (p : FineFace N) :
    p ∈ boundaryFaces N ↔ faceEdge p ∈ boundaryEdges N := by simp [boundaryFaces]

@[simp] theorem faceEdge_mirror (p : FineFace N) :
    faceEdge (faceMirror p) = edgeMirror (faceEdge p) := rfl

@[simp] theorem faceMirror_twice (p : FineFace N) : faceMirror (faceMirror p) = p := by
  have h := congrArg (fun e : FineEdge N => e.1) (edgeMirror_twice (faceEdge p))
  exact Prod.ext h rfl

theorem mem_positiveFaces_mirror (p : FineFace N) :
    p ∈ positiveFaces N ↔ faceMirror p ∈ negativeFaces N := by
  rw [mem_positiveFaces,mem_negativeFaces,faceEdge_mirror,mem_positiveEdges_mirror]

theorem face_partition (N : ℕ+) :
    boundaryFaces N ∪ positiveFaces N ∪ negativeFaces N = Finset.univ ∧
    Disjoint (boundaryFaces N) (positiveFaces N) ∧
    Disjoint (boundaryFaces N ∪ positiveFaces N) (negativeFaces N) := by
  obtain ⟨hu,hd,hk⟩ := edge_partition N
  refine ⟨?_,?_,?_⟩
  · ext p
    have h : faceEdge p ∈ boundaryEdges N ∪ positiveEdges N ∪ negativeEdges N := by
      rw [hu]
      exact Finset.mem_univ _
    simp only [Finset.mem_union] at h
    simpa only [Finset.mem_union,Finset.mem_univ,iff_true,mem_positiveFaces,
      mem_negativeFaces,mem_boundaryFaces] using h
  · refine Finset.disjoint_left.mpr fun p hb hp => ?_
    exact Finset.disjoint_left.mp hd ((mem_boundaryFaces p).mp hb) ((mem_positiveFaces p).mp hp)
  · refine Finset.disjoint_left.mpr fun p hp hn => ?_
    refine Finset.disjoint_left.mp hk ?_ ((mem_negativeFaces p).mp hn)
    simpa only [Finset.mem_union,mem_positiveFaces,mem_boundaryFaces] using hp

theorem face_prod_split {A : Type*} [CommMonoid A] (f : FineFace N → A) :
    (∏ p, f p) = (∏ p ∈ boundaryFaces N, f p) * (∏ p ∈ positiveFaces N, f p) *
      ∏ p ∈ positiveFaces N, f (faceMirror p) := by
  have hb : Function.Involutive (faceMirror (N:=N)) := faceMirror_twice
  have hr : (∏ p ∈ positiveFaces N, f (faceMirror p)) = ∏ p ∈ negativeFaces N, f p :=
    Finset.prod_bijective faceMirror hb.bijective mem_positiveFaces_mirror (fun _ _ => rfl)
  obtain ⟨hu,hd,hk⟩ := face_partition N
  rw [hr,← Finset.prod_union hd,← Finset.prod_union hk,hu]

theorem mem_upper_edges (x : Lattice (N*2)) (i : Fin 4) :
    (x,i) ∈ boundaryEdges N ∪ positiveEdges N ↔
      if i = 3 then (x 3).val < N.val else (x 3).val ≤ N.val := by
  rw [Finset.mem_union,mem_boundaryEdges,mem_positiveEdges]
  by_cases hi : i = 3
  · subst i
    simp
  · simp only [if_neg hi]
    constructor
    · rintro (⟨_,he⟩ | ht) <;> omega
    · intro ht
      by_cases he : (x 3).val = 0 ∨ (x 3).val = N.val
      · exact Or.inl ⟨hi,he⟩
      · exact Or.inr (by omega)

private theorem space_step_val {M : ℕ+} (x : Lattice M) {i : Fin 4} (hi : i ≠ 3) :
    ((x + unitStep i : Lattice M) 3).val = (x 3).val := by
  simp [unitStep,Ne.symm hi]

private theorem time_step_val (x : Lattice (N*2)) (ht : (x 3).val < N.val) :
    ((x + unitStep 3 : Lattice (N*2)) 3).val = (x 3).val + 1 := by
  have he : (x 3).val + 1 < (N*2 : ℕ+).val := by
    change _ < N.val*2
    omega
  have e := ZMod.val_natCast_of_lt he
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
  simp only [Pi.add_apply,unitStep,Pi.single_eq_same]
  exact e

/-- A positive plaquette reads only the positive and fixed boundary links. -/
theorem positive_plaquette_congr {U V : GaugeField (N*2)} (p : FineFace N)
    (hp : p ∈ positiveFaces N) (hij : p.2.1 < p.2.2)
    (h : ∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) :
    plaquette U p.1 p.2.1 p.2.2 = plaquette V p.1 p.2.1 p.2.2 := by
  rcases p with ⟨x,i,j⟩
  change i < j at hij
  have hi : i ≠ 3 := by omega
  rw [mem_positiveFaces,mem_positiveEdges] at hp
  simp only [faceEdge] at hp
  have ht : (x 3).val < N.val := by split_ifs at hp <;> omega
  have h₁ : (x,i) ∈ boundaryEdges N ∪ positiveEdges N := by
    rw [mem_upper_edges,if_neg hi]
    exact ht.le
  have h₂ : (x+unitStep i,j) ∈ boundaryEdges N ∪ positiveEdges N := by
    rw [mem_upper_edges,space_step_val x hi]
    split_ifs <;> omega
  have h₃ : (x,j) ∈ boundaryEdges N ∪ positiveEdges N := by
    rw [mem_upper_edges]
    split_ifs <;> omega
  have h₄ : (x+unitStep j,i) ∈ boundaryEdges N ∪ positiveEdges N := by
    rw [mem_upper_edges,if_neg hi]
    by_cases hj : j = 3
    · subst j
      rw [time_step_val x ht]
      omega
    · rw [space_step_val x hj]
      exact ht.le
  change plaquette U x i j = plaquette V x i j
  rw [plaquette,plaquette,h _ h₁,h _ h₂,h _ h₃,h _ h₄]

/-- A boundary plaquette reads only the fixed boundary links. -/
theorem boundary_plaquette_congr {U V : GaugeField (N*2)} (p : FineFace N)
    (hp : p ∈ boundaryFaces N) (hij : p.2.1 < p.2.2)
    (h : ∀ e ∈ boundaryEdges N, U e = V e) :
    plaquette U p.1 p.2.1 p.2.2 = plaquette V p.1 p.2.1 p.2.2 := by
  rcases p with ⟨x,i,j⟩
  change i < j at hij
  have hi : i ≠ 3 := by omega
  rw [mem_boundaryFaces,mem_boundaryEdges] at hp
  simp only [faceEdge] at hp
  obtain ⟨hj,ht⟩ := hp
  have h₁ : (x,i) ∈ boundaryEdges N := (mem_boundaryEdges _).mpr ⟨hi,ht⟩
  have h₂ : (x+unitStep i,j) ∈ boundaryEdges N := by
    simp only [mem_boundaryEdges,space_step_val x hi]
    exact ⟨hj,ht⟩
  have h₃ : (x,j) ∈ boundaryEdges N := (mem_boundaryEdges _).mpr ⟨hj,ht⟩
  have h₄ : (x+unitStep j,i) ∈ boundaryEdges N := by
    simp only [mem_boundaryEdges,space_step_val x hj]
    exact ⟨hi,ht⟩
  change plaquette U x i j = plaquette V x i j
  rw [plaquette,plaquette,h _ h₁,h _ h₂,h _ h₃,h _ h₄]

end
end Paper.Reflection

/-! # Haar disintegration at the two fixed planes

The unused coordinates integrate to one. The common coordinates are
sampled only once, including links on both fixed time slices.
-/
namespace Paper.Reflection
open MeasureTheory
noncomputable section
variable {N : ℕ+}

def linkPatch (s : Finset (FineEdge N)) (x y : GaugeField (N*2)) :
    GaugeField (N*2) := fun i => if i ∈ s then x i else y i

theorem linkPatch_haar (s : Finset (FineEdge N)) :
    let μ := gaugeMeasure (N*2)
    MeasurePreserving (fun v => linkPatch s v.1 v.2) (μ.prod μ) μ := by
  intro μ
  let f (i : FineEdge N) : SU2 × SU2 → SU2 := if i ∈ s then Prod.fst else Prod.snd
  have h (i : FineEdge N) : MeasurePreserving (f i) (haar.prod haar) haar := by
    unfold f
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have q := measurePreserving_arrowProdEquivProdArrow SU2 SU2 (FineEdge N)
    (fun _ => haar) (fun _ => haar)
  have e : (fun v : GaugeField (N*2) × GaugeField (N*2) => linkPatch s v.1 v.2) =
      (fun a i => f i (a i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (FineEdge N)).symm := by
    funext v i
    change (if i ∈ s then v.1 i else v.2 i) = f i (v.1 i,v.2 i)
    unfold f
    split <;> rfl
  rw [e]
  exact (measurePreserving_pi _ _ h).comp (q.symm _)

private theorem haar_inverse : MeasurePreserving (Inv.inv : SU2 → SU2) haar haar := by
  haveI : haar.IsMulRightInvariant := by
    constructor
    intro g
    apply Eq.symm
    refine (Measure.haarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts SU2) _).2 ?_
    change (Measure.map _ haar) Set.univ = 1
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
    simp
  haveI : haar.IsInvInvariant := by
    constructor
    apply Eq.symm
    refine (Measure.haarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts SU2) _).2 ?_
    change (Measure.map Inv.inv haar) Set.univ = 1
    rw [Measure.map_apply measurable_inv MeasurableSet.univ]
    simp
  exact Measure.measurePreserving_inv _

theorem mirrorFineLinks_haar (N : ℕ+) :
    MeasurePreserving (mirrorFineLinks (N:=N)) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) := by
  let g (a : FineEdge N) (x : SU2) := if a.2 = 3 then x⁻¹ else x
  have he (a : FineEdge N) : MeasurePreserving (g a) haar haar := by
    unfold g
    by_cases h : a.2 = 3
    · simp only [if_pos h]
      exact haar_inverse
    · simp only [if_neg h]
      exact MeasurePreserving.id haar
  let R : Equiv.Perm (FineEdge N) := ⟨edgeMirror,edgeMirror,edgeMirror_twice,edgeMirror_twice⟩
  have hp := measurePreserving_piCongrLeft (α:=fun _ : FineEdge N => SU2) (fun _ => haar) R
  have hx : mirrorFineLinks (N:=N) = (fun a i => g i (a i)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : FineEdge N => SU2) R) := by
    funext U e
    obtain ⟨j,rfl⟩ := R.surjective e
    rw [mirrorFineLinks_edge,show edgeMirror (R j) = j from edgeMirror_twice j]
    simp only [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply,g]
  rw [hx]
  exact (measurePreserving_pi _ _ he).comp hp

def splice (G X Y : GaugeField (N*2)) : GaugeField (N*2) :=
  linkPatch (boundaryEdges N) G (linkPatch (positiveEdges N) X (mirrorFineLinks Y))

theorem splice_haar (N : ℕ+) :
    let μ := gaugeMeasure (N*2)
    MeasurePreserving (fun p => splice p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) μ := by
  intro μ
  exact (linkPatch_haar (boundaryEdges N)).comp ((MeasurePreserving.id μ).prod
    ((linkPatch_haar (positiveEdges N)).comp ((MeasurePreserving.id μ).prod (mirrorFineLinks_haar N))))

theorem splice_boundary (G X Y : GaugeField (N*2)) {e : FineEdge N}
    (h : e ∈ boundaryEdges N) : splice G X Y e = G e := by
  simp only [splice,linkPatch,if_pos h]

theorem splice_positive (G X Y : GaugeField (N*2)) {e : FineEdge N}
    (h : e ∈ positiveEdges N) : splice G X Y e = X e := by
  have hn : e ∉ boundaryEdges N := fun hb =>
    Finset.disjoint_left.mp (edge_partition N).2.1 hb h
  simp only [splice,linkPatch,if_neg hn,if_pos h]

theorem splice_negative (G X Y : GaugeField (N*2)) {e : FineEdge N}
    (h : e ∈ negativeEdges N) : splice G X Y e = mirrorFineLinks Y e := by
  have hn : e ∉ boundaryEdges N ∪ positiveEdges N := fun hp =>
    Finset.disjoint_left.mp (edge_partition N).2.2 hp h
  rw [Finset.mem_union,not_or] at hn
  simp only [splice,linkPatch,if_neg hn.1,if_neg hn.2]

theorem splice_mirror (G X Y : GaugeField (N*2)) :
    mirrorFineLinks (splice G X Y) = splice G Y X := by
  funext e
  have h : e ∈ boundaryEdges N ∪ positiveEdges N ∪ negativeEdges N := by
    rw [(edge_partition N).1]
    exact Finset.mem_univ _
  rw [Finset.mem_union,Finset.mem_union] at h
  rcases h with (hb|hp)|hn
  · rw [mirrorFineLinks_boundary _ _ hb,splice_boundary _ _ _ hb,splice_boundary _ _ _ hb]
  · have hn := (mem_positiveEdges_mirror e).mp hp
    rw [splice_positive _ _ _ hp,mirrorFineLinks_edge,splice_negative _ _ _ hn,
      ← mirrorFineLinks_edge,mirrorFineLinks_twice]
  · have hp := (mem_positiveEdges_mirror (edgeMirror e)).mpr (by rwa [edgeMirror_twice])
    rw [splice_negative _ _ _ hn,mirrorFineLinks_edge,splice_positive _ _ _ hp,
      ← mirrorFineLinks_edge]

theorem mirrorFineLinks_continuous (N : ℕ+) : Continuous (mirrorFineLinks (N:=N)) := by
  refine continuous_pi fun e => ?_
  simp only [mirrorFineLinks_edge]
  by_cases h : e.2 = 3
  · simp only [if_pos h]
    exact (continuous_apply _).inv
  · simp only [if_neg h]
    exact continuous_apply _

theorem splice_continuous (G : GaugeField (N*2)) :
    Continuous fun p : GaugeField (N*2) × GaugeField (N*2) => splice G p.1 p.2 := by
  refine continuous_pi fun e => ?_
  by_cases hb : e ∈ boundaryEdges N
  · simp only [splice_boundary _ _ _ hb]
    exact continuous_const
  by_cases hp : e ∈ positiveEdges N
  · simp only [splice_positive _ _ _ hp]
    exact (continuous_apply _).comp continuous_fst
  simp only [splice,linkPatch,if_neg hb,if_neg hp]
  exact (continuous_apply e).comp ((mirrorFineLinks_continuous N).comp continuous_snd)

theorem splice_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : GaugeField (N*2) → E) (h : Integrable f (gaugeMeasure (N*2))) :
    let μ := gaugeMeasure (N*2)
    (∫ U, f U ∂μ) = ∫ G, ∫ p, f (splice G p.1 p.2) ∂μ.prod μ ∂μ := by
  intro μ
  let ν := μ.prod (μ.prod μ)
  let F := fun p : GaugeField (N*2) × GaugeField (N*2) × GaugeField (N*2) =>
    splice p.1 p.2.1 p.2.2
  have he : MeasurePreserving F ν μ := splice_haar N
  have hg : ∫ U, f U ∂μ = ∫ p, f (F p) ∂ν := by
    rw [← he.map_eq]
    exact integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ h.aestronglyMeasurable)
  rw [hg]
  exact integral_prod _ ((he.integrable_comp h.aestronglyMeasurable).mpr h)

end
end Paper.Reflection

/-! # Splitting the actual doubled Wilson weight and the interior tilt -/
namespace Paper.Reflection
open MeasureTheory
noncomputable section
variable {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
variable (G X Y : GaugeField (N*2))

def planeWeight (β : ℝ) (c : SU2 → ℝ) (G : GaugeField (N*2)) : ℝ :=
  ∏ p ∈ boundaryFaces N, faceWeight β c G p

def sideWeight (β : ℝ) (c : SU2 → ℝ) (G X : GaugeField (N*2)) : ℝ :=
  ∏ p ∈ positiveFaces N, faceWeight β c (splice G X X) p

include hc in
theorem planeWeight_nonneg : 0 ≤ planeWeight β c G :=
  Finset.prod_nonneg fun p _ => faceWeight_nonneg β hc G p

include hc in
theorem sideWeight_nonneg : 0 ≤ sideWeight β c G X :=
  Finset.prod_nonneg fun p _ => faceWeight_nonneg β hc _ p

theorem planeWeight_splice (c : SU2 → ℝ) :
    planeWeight β c (splice G X Y) = planeWeight β c G := by
  unfold planeWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold faceWeight
  split
  · rename_i hij
    rw [boundary_plaquette_congr (U:=splice G X Y) (V:=G) p hp hij
      (fun _ he => splice_boundary G X Y he)]
  · rfl

theorem sideWeight_splice (c : SU2 → ℝ) :
    (∏ p ∈ positiveFaces N, faceWeight β c (splice G X Y) p) = sideWeight β c G X := by
  have he : ∀ e ∈ boundaryEdges N ∪ positiveEdges N, splice G X Y e = splice G X X e := by
    intro e h
    rcases Finset.mem_union.mp h with hb|hp
    · rw [splice_boundary _ _ _ hb,splice_boundary _ _ _ hb]
    · rw [splice_positive _ _ _ hp,splice_positive _ _ _ hp]
  unfold sideWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold faceWeight
  split
  · rename_i hij
    rw [positive_plaquette_congr p hp hij he]
  · rfl

include hc in
theorem wilsonWeight_splice :
    wilsonWeight β c (splice G X Y) = planeWeight β c G * sideWeight β c G X * sideWeight β c G Y := by
  have he (p : FineFace N) : faceWeight β c (splice G X Y) (faceMirror p) =
      faceWeight β c (splice G Y X) p := by
    rcases p with ⟨x,i,j⟩
    rw [← splice_mirror G X Y]
    exact (faceWeight_mirror β hc (splice G X Y) x i j).symm
  rw [wilsonWeight_eq,face_prod_split]
  simp_rw [he]
  rw [sideWeight_splice,sideWeight_splice]
  exact congrArg (fun a => a * sideWeight β c G X * sideWeight β c G Y)
    (planeWeight_splice β G X Y c)

variable (cut : Lattice N) (u : ℝ) (k : ℕ)

theorem halfWeight_splice : halfWeight cut u k (splice G X Y) = halfWeight cut u k X := by
  have hn := N.pos
  unfold halfWeight
  refine congrArg (fun r : ℝ => Real.exp (-r)) ?_
  refine traceInterior_fine cut u k 3 0 (N.val/2) (by omega) (by omega)
    (U:=splice G X Y) (V:=X) ?_
  intro y i h₁ h₂
  apply splice_positive
  rw [mem_positiveEdges]
  change if i = 3 then (y 3).val < N.val else 0 < (y 3).val ∧ (y 3).val < N.val
  split <;> omega

def reflectedWeight (β : ℝ) (c : SU2 → ℝ) (cut : Lattice N)
    (u : ℝ) (k : ℕ) (U : GaugeField (N*2)) : ℝ :=
  wilsonWeight β c U * halfWeight cut u k U * halfWeight cut u k (mirrorFineLinks U)

include hc in
theorem reflectedWeight_splice :
    reflectedWeight β c cut u k (splice G X Y) =
      planeWeight β c G * (sideWeight β c G X * halfWeight cut u k X) *
        (sideWeight β c G Y * halfWeight cut u k Y) := by
  rw [reflectedWeight,wilsonWeight_splice β hc,splice_mirror,halfWeight_splice,halfWeight_splice]
  ring

include hc in
theorem reflectedWeight_continuous : Continuous (reflectedWeight β c cut u k) :=
  ((wilsonFamily N β hc).continuous.mul (halfWeight_continuous cut u k)).mul
    ((halfWeight_continuous cut u k).comp (mirrorFineLinks_continuous N))

end
end Paper.Reflection

/-! # The reflected Wilson integral of paired transfer readings

All auxiliary coordinates have the target Haar law. Only identification
on the support of the cutoff is needed. The scalar reading may be
arbitrary on excluded configurations.
-/
namespace Paper.Reflection
open Matrix MeasureTheory
noncomputable section
variable {N : ℕ+} {n ι X : Type} [Fintype n] [DecidableEq n] [Fintype ι]

theorem pairedReading_scale (A : X → Matrix n n ℂ) (D : X → ι → Matrix n n ℂ)
    (B F : X → Matrix n n ℂ) (v : X → n → ℂ) (w : X → ℝ) (x y : X) :
    pairedReading A D B F (fun z => w z • v z) x y =
      w x * w y * pairedReading A D B F v x y := by
  unfold pairedReading
  dsimp only
  rw [star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
      Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc (w x) (w y)]

variable (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (cut : Lattice N) (u : ℝ) (k : ℕ)
variable (f : GaugeField (N*2) → ℝ)
variable (hf : ContinuousOn f {U | Regular (fermionLinks U)})
include hc hf

theorem reflected_integrable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {g : Z → GaugeField (N*2)} (hg : Continuous g) :
    Integrable (fun z => reflectedWeight β c cut u k (g z) * f (g z)) μ := by
  let S := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have hs : IsClosed S := regular_closed.preimage links_continuous
  have ht : ContinuousOn (fun z => reflectedWeight β c cut u k (g z) * f (g z)) (g ⁻¹' S) :=
    ((reflectedWeight_continuous β hc cut u k).comp hg).continuousOn.mul
      (hf.comp hg.continuousOn (fun _ h => h))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (ht.integrableOn_compact (hs.preimage hg).isCompact)
  intro z hz
  apply (wilsonFamily N β hc).regular (g z)
  intro h
  change wilsonWeight β c (g z) = 0 at h
  exact hz (by simp [reflectedWeight,h])

theorem reflected_positive
    (A : GaugeField (N*2) → GaugeField (N*2) → Matrix n n ℂ)
    (D : GaugeField (N*2) → GaugeField (N*2) → ι → Matrix n n ℂ)
    (B F : GaugeField (N*2) → GaugeField (N*2) → Matrix n n ℂ)
    (v : GaugeField (N*2) → GaugeField (N*2) → n → ℂ)
    (h : ∀ G X Y, wilsonWeight β c (splice G X Y) ≠ 0 →
      f (splice G X Y) = pairedReading (A G) (D G) (B G) (F G) (v G) X Y) :
    0 ≤ ∫ U, reflectedWeight β c cut u k U * f U ∂gaugeMeasure (N*2) := by
  let μ := gaugeMeasure (N*2)
  let t := fun U => reflectedWeight β c cut u k U * f U
  have hi : Integrable t μ := reflected_integrable β hc cut u k f hf (g:=id) continuous_id
  rw [splice_integral t hi]
  apply integral_nonneg
  intro G
  let q := fun X Y => t (splice G X Y)
  have hp : Integrable (Function.uncurry q) (μ.prod μ) :=
    reflected_integrable β hc cut u k f hf (splice_continuous G)
  have hd : Integrable (fun X => q X X) μ :=
    reflected_integrable β hc cut u k f hf ((splice_continuous G).comp (continuous_id.prodMk continuous_id))
  have hs (m : ℕ) (a : Fin m → GaugeField (N*2)) : 0 ≤ ∑ i, ∑ j, q (a i) (a j) := by
    let w := fun X => sideWeight β c G X * halfWeight cut u k X
    let V := fun X => w X • v G X
    have he (X Y) : q X Y = planeWeight β c G *
        pairedReading (A G) (D G) (B G) (F G) V X Y := by
      have hr := reflectedWeight_splice β hc G X Y cut u k
      change reflectedWeight β c cut u k (splice G X Y) * f (splice G X Y) = _
      rw [pairedReading_scale (w:=w) (v:=v G),← mul_assoc,← mul_assoc]
      change _ = planeWeight β c G * w X * w Y * _
      rw [← show reflectedWeight β c cut u k (splice G X Y) = planeWeight β c G * w X * w Y from hr]
      by_cases hz : wilsonWeight β c (splice G X Y) = 0
      · simp only [reflectedWeight,hz,zero_mul]
      rw [h G X Y hz]
    simp_rw [he,← Finset.mul_sum]
    exact mul_nonneg (planeWeight_nonneg β hc G)
      (paired_sample (A G) (D G) (B G) (F G) V a)
  have hh := gram_integral_nonneg q hp hd hs
  rw [integral_integral hp] at hh
  exact hh

end
end Paper.Reflection
