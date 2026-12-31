import AuxBoundary.FineBoundaryTopology

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineReflection.lean` by Renko6626 (commit `fd26954ee`);
only the module names and the namespace (`Step18Aux.Boundary` there) are changed. -/

/-! Exact site reflection t↦−t on the actual doubled torus. For normal
positive-root links the reflected root shifts back by one fine step and
the transporter is inverted. Tangential boundary links are fixed. -/
set_option autoImplicit false
noncomputable section
namespace AuxBoundary
open Paper

def swapSlab : Slab → Slab
  | .boundary => .boundary
  | .plus => .minus
  | .minus => .plus

@[simp] theorem swapSlab_twice (s : Slab) : swapSlab (swapSlab s)=s := by cases s <;> rfl

def reflectSite {N : ℕ+} (axis : Fin 4) (x : FineSite N) : FineSite N :=
  fun i=>if i=axis then -x i else x i

@[simp] theorem reflectSite_axis {N : ℕ+} (axis : Fin 4) (x : FineSite N) :
    reflectSite axis x axis= -x axis := by simp [reflectSite]

theorem reflectSite_tangent {N : ℕ+} (axis i : Fin 4) (x : FineSite N) (hi : i≠axis) :
    reflectSite axis x i=x i := by simp [reflectSite,hi]

@[simp] theorem reflectSite_twice {N : ℕ+} (axis : Fin 4) (x : FineSite N) :
    reflectSite axis (reflectSite axis x)=x := by
  funext i
  by_cases hi:i=axis <;> simp [reflectSite,hi]; abel

theorem reflectSite_shift_tan {N : ℕ+} (axis i : Fin 4) (x : FineSite N) (hi : i≠axis) :
    reflectSite axis (x+unitStep (N:=N*2) i)=reflectSite axis x+unitStep (N:=N*2) i := by
  funext j
  by_cases h:j=axis
  · subst j
    simp [reflectSite,unitStep,Pi.single_eq_of_ne (Ne.symm hi)]
    abel
  · simp [reflectSite,h]

theorem reflectSite_shift_normal {N : ℕ+} (axis : Fin 4) (x : FineSite N) :
    reflectSite axis (x+unitStep (N:=N*2) axis)=reflectSite axis x-unitStep (N:=N*2) axis := by
  funext j
  by_cases h:j=axis
  · subst j
    simp [reflectSite,unitStep]
    exact (show -(x axis+(1:ZMod (N*2 : ℕ+).val)) = -x axis-1 from by abel)
  · simp [reflectSite,h,unitStep]
    exact (add_zero (x j)).trans (sub_zero (x j)).symm

theorem reflectSite_sub_normal {N : ℕ+} (axis : Fin 4) (x : FineSite N) :
    reflectSite axis (x-unitStep (N:=N*2) axis)=reflectSite axis x+unitStep (N:=N*2) axis := by
  have h := reflectSite_shift_normal (N:=N) axis (x-unitStep (N:=N*2) axis)
  rw [sub_add_cancel] at h
  rw [h,sub_add_cancel]

/-- Positive-root reindexing. The normal orientation reversal is accounted
for in reflectGauge, not omitted from the link data. -/
def reflectLink {N : ℕ+} (axis : Fin 4) (e : FineLink N) : FineLink N :=
  (if e.2=axis then reflectSite axis e.1-unitStep (N:=N*2) axis else reflectSite axis e.1,e.2)

@[simp] theorem reflectLink_dir {N : ℕ+} (axis : Fin 4) (e : FineLink N) :
    (reflectLink axis e).2=e.2 := rfl

theorem reflectLink_twice {N : ℕ+} (axis : Fin 4) (e : FineLink N) :
    reflectLink axis (reflectLink axis e)=e := by
  rcases e with ⟨x,i⟩
  by_cases hi:i=axis
  · simp [reflectLink,hi,reflectSite_sub_normal (N:=N) axis]
  · simp [reflectLink,hi]

def reflectGauge {N : ℕ+} (axis : Fin 4) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e=>if e.2=axis then (U (reflectLink (N:=N) axis e))⁻¹ else U (reflectLink (N:=N) axis e)

theorem reflectGauge_twice {N : ℕ+} (axis : Fin 4) (U : GaugeField (N*2)) :
    reflectGauge (N:=N) axis (reflectGauge (N:=N) axis U)=U := by
  funext e
  by_cases he:e.2=axis <;> simp [reflectGauge,he,reflectLink_twice]

def reflectFace {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N) : FinePlaquette N :=
  (if p.2.1=axis ∨ p.2.2=axis then reflectSite axis p.1-unitStep (N:=N*2) axis else reflectSite axis p.1,p.2)

@[simp] theorem reflectFace_dirs {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N) :
    (reflectFace axis p).2=p.2 := rfl

theorem reflectFace_twice {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N) :
    reflectFace axis (reflectFace axis p)=p := by
  rcases p with ⟨x,i,j⟩
  by_cases h:i=axis ∨ j=axis
  · simp [reflectFace,h,reflectSite_sub_normal (N:=N) axis]
  · simp [reflectFace,h]

/-- Arithmetic of the normal edge's reflected root, including the torus wrap:
(-t-1) mod 2N has value 2N−1−t.val. -/
theorem val_reflected_normal {N : ℕ+} (z : ZMod (N*2 : ℕ+).val) :
    (-z-1).val=N.val*2-1-z.val := by
  have hN := N.pos
  have ht : z.val<N.val*2 := ZMod.val_lt _
  have he : -z-1=-(z+1) := by abel
  rw [he,ZMod.neg_val]
  have hn : (N*2 : ℕ+).val≠1 := by
    change N.val*2≠1
    omega
  have hz : (z+1).val=(z.val+1)%(N.val*2) := by
    rw [ZMod.val_add,ZMod.val_one'' hn]
    rfl
  by_cases h : z.val+1<N.val*2
  · rw [Nat.mod_eq_of_lt h] at hz
    have hne : z+1≠0 := by intro h0; rw [h0,ZMod.val_zero] at hz; omega
    rw [if_neg hne,hz]
    change N.val*2-(z.val+1)=_
    omega
  · have ht' : z.val+1=N.val*2 := by omega
    rw [ht',Nat.mod_self] at hz
    rw [if_pos ((ZMod.val_eq_zero _).mp hz)]
    omega

theorem normalTag_reflect {N : ℕ+} (z : ZMod (N*2 : ℕ+).val) :
    normalTag N (-z-1).val=swapSlab (normalTag N z.val) := by
  have ht : z.val<N.val*2 := ZMod.val_lt _
  have hN := N.pos
  rw [val_reflected_normal (N:=N)]
  unfold normalTag
  split_ifs <;> simp_all [swapSlab] <;> omega

theorem tangentTag_reflect {N : ℕ+} (z : ZMod (N*2 : ℕ+).val) :
    tangentTag N (-z).val=swapSlab (tangentTag N z.val) := by
  have ht : z.val<N.val*2 := ZMod.val_lt _
  have hN := N.pos
  rw [ZMod.neg_val]
  by_cases hz:z=0
  · subst z
    simp only [ZMod.val_zero,tangentTag,swapSlab,true_or,if_true]
  · rw [if_neg hz]
    have h0 : z.val≠0 := fun h=>(hz ((ZMod.val_eq_zero _).mp h))
    change tangentTag N (N.val*2-z.val)=_
    unfold tangentTag normalTag
    split_ifs <;> simp_all [swapSlab] <;> omega

theorem reflectLink_tag {N : ℕ+} (axis : Fin 4) (e : FineLink N) :
    linkTag axis (reflectLink axis e)=swapSlab (linkTag axis e) := by
  rcases e with ⟨x,i⟩
  by_cases hi:i=axis
  · subst i
    unfold reflectLink linkTag
    dsimp only
    simp only [if_true,Pi.sub_apply,reflectSite_axis,unitStep,Pi.single_eq_same]
    exact normalTag_reflect (N:=N) (x axis)
  · unfold reflectLink linkTag
    dsimp only
    simp only [if_neg hi,reflectSite_axis]
    exact tangentTag_reflect (N:=N) (x axis)

theorem reflectFace_tag {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N) :
    faceTag axis (reflectFace axis p)=swapSlab (faceTag axis p) := by
  rcases p with ⟨x,i,j⟩
  by_cases h:i=axis ∨ j=axis
  · unfold reflectFace faceTag
    dsimp only
    simp only [if_pos h,Pi.sub_apply,reflectSite_axis,unitStep,Pi.single_eq_same]
    exact normalTag_reflect (N:=N) (x axis)
  · unfold reflectFace faceTag
    dsimp only
    simp only [if_neg h,reflectSite_axis]
    exact tangentTag_reflect (N:=N) (x axis)

/-- Actual shared tangential boundary links are fixed pointwise, not
mapped to a second independent boundary or to conjugated coordinates. -/
theorem reflectSite_boundary {N : ℕ+} (axis : Fin 4) (x : FineSite N)
    (h : (x axis).val=0 ∨ (x axis).val=N.val) :
    reflectSite axis x=x := by
  funext i
  by_cases hi:i=axis
  · subst i
    rw [reflectSite_axis]
    rcases h with h0|hN
    · rw [(ZMod.val_eq_zero _).mp h0,neg_zero]
    · apply ZMod.val_injective
      rw [ZMod.neg_val]
      have hn : x axis≠0 := by
        intro h0; rw [h0,ZMod.val_zero] at hN
        have := N.pos
        omega
      rw [if_neg hn,hN]
      change N.val*2-N.val=N.val
      omega
  · exact reflectSite_tangent (N:=N) axis i x hi

theorem link_boundary_tangent {N : ℕ+} (axis : Fin 4) (e : FineLink N)
    (h : linkTag axis e=.boundary) : e.2≠axis := by
  intro he
  simp [linkTag,he,normalTag] at h
  split_ifs at h

theorem reflectLink_boundary {N : ℕ+} (axis : Fin 4) (e : FineLink N)
    (h : linkTag axis e=.boundary) : reflectLink axis e=e := by
  rcases e with ⟨x,i⟩
  have hi : i≠axis := link_boundary_tangent axis (N:=N) (x,i) h
  have ht : (x axis).val=0 ∨ (x axis).val=N.val := by
    rw [linkTag_tangent (N:=N) axis i x hi] at h
    unfold tangentTag at h
    split_ifs at h with ht
    · exact ht
    · unfold normalTag at h
      split_ifs at h
  simp [reflectLink,hi,reflectSite_boundary (N:=N) axis x ht]

theorem reflectGauge_boundary {N : ℕ+} (axis : Fin 4) (U : GaugeField (N*2))
    (e : FineLink N) (he : linkTag axis e=.boundary) :
    reflectGauge (N:=N) axis U e=U e := by
  simp [reflectGauge,link_boundary_tangent (N:=N) axis e he,reflectLink_boundary (N:=N) axis e he]

#print axioms reflectLink_twice
#print axioms reflectGauge_twice
#print axioms reflectFace_twice
#print axioms val_reflected_normal
#print axioms reflectLink_tag
#print axioms reflectFace_tag
#print axioms reflectGauge_boundary
end AuxBoundary
