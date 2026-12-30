import PeriodicContours

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeTorusWeight (indexNatLength indexNatLength_cast)
open XuGap.ActualStationaryAxialChain948 (Corner Chain edge path)
open XuGap.ActualStationaryAxialChain948 (path_append edge_reverse same_endpoint_corners reachable)

/-!
## Orient each signed corner as the correct positive-axis square
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

def leadSite (z : Index) (a b : Step) : Index :=
  z + (if a.2 then 0 else stepVector a) + (if b.2 then 0 else stepVector b)

def cornerChain (z : Index) (a b : Step) :=
  XuGap.ActualStationaryAxialChain948.edge z a +
  XuGap.ActualStationaryAxialChain948.edge (z+stepVector a) b -
  XuGap.ActualStationaryAxialChain948.edge z b -
  XuGap.ActualStationaryAxialChain948.edge (z+stepVector b) a

theorem corner_order (z : Index) (a b : Step) :
    cornerChain z a b =
      if a.2 = b.2 then cornerChain (leadSite z a b) (a.1,true) (b.1,true)
      else -cornerChain (leadSite z a b) (a.1,true) (b.1,true) := by
  have flip (i : Fin 4) : stepVector (i,false) = -stepVector (i,true) := by
    exact eq_neg_of_add_eq_zero_right (XuGap.ActualMagneticSignedPaths.stepVector_opposite (i,true))
  rcases a with ⟨i,_|_⟩ <;> rcases b with ⟨j,_|_⟩ <;>
    simp only [cornerChain,leadSite,XuGap.ActualStationaryAxialChain948.edge,flip,
      Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] <;>
    simp only [add_neg_cancel_right,show ∀ u v w : Index, u+v+w = u+w+v from
      fun _ _ _ => add_right_comm _ _ _] <;> abel_nf

def formSquare (B : LinkValues n) (j : Fin 3) (x : Site n) (i k : Fin 4) :=
  B x i j + B (positionStep x (i,true)) k j - B x k j - B (positionStep x (k,true)) i j

omit [NeZero n] in
theorem order_form (B : LinkValues n) (j : Fin 3) (u : Site n) (z : Index) (i k : Fin 4) :
    edgeForm u B j (cornerChain z (i,true) (k,true)) =
      formSquare B j (liftedSite u z) i k := by
  simp [formSquare,cornerChain,map_sub,map_add,form_step,signedForm,lifted_step,positionStep]
end

/-!
## The same elementary and period labels for the periodic Taylor coefficient and the magnetic read
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

def LoopSlot.principal (B : LinkValues n) : LoopSlot n → ℂ
  | .localSquare x p i k h j => formSquare B j (.localSquare x p i k h j : LoopSlot n).site i k
  | .winding x p s j => formPath B j (.winding x p s j : LoopSlot n).site (List.replicate n s)

def axialBase (u : Site n) (z : Index) := shortest (axialLift u (liftedSite u z))

theorem axial_base_site (u : Site n) (z : Index) :
    neutralSite n (endSite (axialBase u z) ((neutralSite n).symm u)) = liftedSite u z := by
  have t := lifted_path u 0 (axialBase u z)
  rw [lifted_zero,zero_add,axialBase,shortest_end,axial_site] at t
  exact t

def cornerSlot (u : Site n) (j : Fin 3) (c : Corner) : LoopSlot n :=
  let r := axialBase u (leadSite c.site c.a c.b)
  if e : c.a.1 = c.b.1 then
    .localSquare ((neutralSite n).symm u) r 0 1 (by decide) j
  else .localSquare ((neutralSite n).symm u) r c.a.1 c.b.1 e j

def cornerSign (c : Corner) : ℂ :=
  if c.a.1 = c.b.1 then 0 else
    (if c.sign then 1 else -1) * (if c.a.2 = c.b.2 then 1 else -1)

theorem corner_unit (c : Corner) : ‖cornerSign c‖ ≤ 1 := by
  unfold cornerSign
  split_ifs <;> norm_num

theorem corner_value (B : LinkValues n) (j : Fin 3) (u : Site n) (c : Corner) :
    edgeForm u B j c.read = cornerSign c * (cornerSlot u j c).principal B := by
  have q : c.read = if c.sign then cornerChain c.site c.a c.b else -cornerChain c.site c.a c.b :=
    rfl
  rw [q,corner_order]
  by_cases h : c.a.1 = c.b.1
  · simp [h,cornerSign,cornerChain]
  unfold cornerSlot cornerSign
  simp only [h,↓reduceDIte,↓reduceIte,LoopSlot.principal,LoopSlot.site,axial_base_site]
  split_ifs <;> simp [order_form]

def periodSlot (u : Site n) (j : Fin 3) (s : Step) : LoopSlot n :=
  .winding ((neutralSite n).symm u) [] s j

theorem period_value (B : LinkValues n) (j : Fin 3) (u : Site n) (s : Step) :
    (periodSlot u j s).principal B = formPath B j u (List.replicate n s) := by
  simp [periodSlot,LoopSlot.principal,LoopSlot.site,endSite]
end

/-!
## Every emitted square is in the lifted support enlarged by two edges
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

theorem lead_word (s : Step) :
    ∃ p : List Step, p.length ≤ 1 ∧
      displacement stepVector p = if s.2 then 0 else stepVector s := by
  split
  · exact ⟨[],by simp,by simp [displacement]⟩
  exact ⟨[s],le_rfl,by simp [displacement]⟩

theorem lead_reach (c : Corner) (h : reachable 0 c.site k) :
    reachable 0 (leadSite c.site c.a c.b) (k+2) := by
  obtain ⟨p,b,e⟩ := h
  obtain ⟨l,f,g⟩ := lead_word c.a
  obtain ⟨r,j,u⟩ := lead_word c.b
  exact ⟨p++l++r,by simp only [List.length_append];omega,
    by rw [leadSite,e,disp_join,disp_join,g,u];abel⟩

theorem reach_box (u : Site n) (z : Index) (h : reachable 0 z k) :
    boxDist u (liftedSite u z) ≤ k := by
  obtain ⟨p,b,e⟩ := h
  rw [zero_add] at e
  subst z
  exact box_upper _ rfl (fun i => (disp_radius p i).trans b)

theorem corner_near (u : Site n) (j : Fin 3) (c : Corner) (h : reachable 0 c.site k) :
    (cornerSlot u j c).radius u ≤ k+2 := by
  have r := reach_box u _ (lead_reach c h)
  unfold cornerSlot
  split <;> simpa only [LoopSlot.radius,LoopSlot.long,LoopSlot.site,axial_base_site,
    Bool.false_eq_true,↓reduceIte] using r

theorem period_near (u : Site n) (j : Fin 3) (p : List Step) (s : Step)
    (b : n*p.length ≤ k) (e : s ∈ p) :
    (periodSlot u j s).radius u ≤ k := by
  have t : 1 ≤ p.length := List.length_pos_of_mem e
  exact le_trans (Nat.le_mul_of_pos_right n t) b
end

/-!
## Bound the coefficients and prove the circulation identity for all link values at once
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

def slotValue (B : LinkValues n) (v : ℂ × LoopSlot n) := v.1 * v.2.principal B

def faceExpansion (u : Site n) (j : Fin 3) (t : List Corner) :
    List (ℂ × LoopSlot n) := t.map fun c => (cornerSign c,cornerSlot u j c)

def longExpansion (u : Site n) (j : Fin 3) (p : List Step) :
    List (ℂ × LoopSlot n) := p.map fun s => (1,periodSlot u j s)

theorem face_value (B : LinkValues n) (u : Site n) (j : Fin 3) (t : List Corner) :
    ((faceExpansion u j t).map (slotValue B)).sum =
      edgeForm u B j (XuGap.ActualStationaryAxialChain948.CornerList.read t) := by
  induction t with
  | nil => simp [faceExpansion,XuGap.ActualStationaryAxialChain948.CornerList.read]
  | cons c t h =>
    simp only [faceExpansion,List.map_cons,List.sum_cons,slotValue,corner_value,map_add,
      XuGap.ActualStationaryAxialChain948.CornerList.read] at h ⊢
    rw [h]

theorem long_value (B : LinkValues n) (u : Site n) (j : Fin 3) (p : List Step) :
    ((longExpansion u j p).map (slotValue B)).sum =
      edgeForm u B j (path 0 (stretchPath n p)) := by
  rw [form_period,lifted_zero]
  simp [longExpansion,List.map_map,Function.comp_def,slotValue,period_value]

theorem axial_filling (b : liftedSite u (displacement stepVector p) = u) (j : Fin 3) :
    ∃ R : List (ℂ × LoopSlot n),
      R.length ≤ 2*p.length^2+p.length ∧
      (∀ v ∈ R, ‖v.1‖ ≤ 1 ∧ v.2.radius u ≤ p.length+2) ∧
      ∀ B, (R.map (slotValue B)).sum = formPath B j u p := by
  obtain ⟨v,t,h,m,g,e⟩ := filled_word b
  refine ⟨faceExpansion u j t ++ longExpansion u j v,?_,?_,?_⟩
  · simpa only [faceExpansion,longExpansion,List.length_append,List.length_map]
      using Nat.add_le_add m (winding_length_limit n v _ h)
  · intro z q
    rw [List.mem_append] at q
    rcases q with q|q
    · obtain ⟨c,r,rfl⟩ := List.mem_map.mp q
      exact ⟨corner_unit c,corner_near u j c (g c r)⟩
    obtain ⟨s,r,rfl⟩ := List.mem_map.mp q
    exact ⟨by simp,(period_near u j v s h r).trans (by omega)⟩
  intro B
  rw [List.map_append,List.sum_append,face_value,long_value,e,map_sub,sub_add_cancel,
    form_path,lifted_zero]
end

/-!
## A single root gauge for every link of a multilinear coefficient
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

def axialRoute (u x : Site n) := shortest (axialLift u x)

def gaugePotential (B : LinkValues n) (u x : Site n) (j : Fin 3) :=
  formPath B j u (axialRoute u x)

def axialContour (u x : Site n) (i : Fin 4) :=
  (axialRoute u x ++ [(i,true)]) ++ backWord (axialRoute u (positionStep x (i,true)))

theorem route_disp (u x : Site n) :
    liftedSite u (displacement stepVector (axialRoute u x)) = x := by
  rw [axialRoute,shortest_end,axial_site]

theorem position_near (x : Site n) (s : Step) : boxDist x (positionStep x s) ≤ 1 := by
  apply box_upper (stepVector (turnStep s)) rfl
  intro i
  simp only [stepVector]
  split_ifs <;> decide

theorem contour_length (u x : Site n) (i : Fin 4) :
    (axialContour u x i).length ≤ 8*boxDist u x + 5 := by
  have a := box_tri u x (positionStep x (i,true))
  have b := position_near x (i,true)
  have c := axial_short u x
  have d := axial_short u (positionStep x (i,true))
  simp only [axialContour,axialRoute,List.length_append,backWord,List.length_map,
    List.length_reverse,List.length_cons,List.length_nil]
  omega

omit [NeZero n] in
theorem lifted_close (u : Site n) (z w : Index) (h : liftedSite u z = liftedSite u w) :
    liftedSite u (z + -w) = u := by
  obtain ⟨p,e⟩ := lifted_congr u w z h.symm
  rw [e,show w+n • p + -w = 0+n • p by abel,lifted_deck,lifted_zero]

theorem contour_forward (u x : Site n) (i : Fin 4) :
    liftedSite u (displacement stepVector (axialRoute u x ++ [(i,true)])) =
      positionStep x (i,true) := by
  rw [disp_join,show displacement stepVector [(i,true)] = stepVector (i,true) by simp [displacement],
    lifted_step,route_disp,positionStep]

theorem closed_contour (u x : Site n) (i : Fin 4) :
    liftedSite u (displacement stepVector (axialContour u x i)) = u := by
  rw [axialContour,disp_join,back_disp]
  exact lifted_close _ _ _ ((contour_forward _ _ _).trans (route_disp _ _).symm)
end

/-!
## Exact axial substitution with constants for every link, all colors and both windings
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

omit [NeZero n] in
theorem form_append (B : LinkValues n) (j : Fin 3) (u : Site n) (l r : List Step) :
    formPath B j u (l++r) = formPath B j u l +
      formPath B j (liftedSite u (displacement stepVector l)) r := by
  have h := congrArg (edgeForm u B j) (path_append 0 l r)
  rw [map_add,form_path,form_path,form_path,lifted_zero,zero_add] at h
  exact h

theorem back_value (B : LinkValues n) (u x : Site n) (j : Fin 3) :
    formPath B j x (backWord (axialRoute u x)) = -gaugePotential B u x j := by
  have h := congrArg (edgeForm u B j) (back_chain 0 (axialRoute u x))
  rw [map_neg,form_path,form_path,lifted_zero,zero_add,route_disp] at h
  exact h

def axialForm (u : Site n) (B : LinkValues n) : LinkValues n :=
  fun x i j => B x i j + gaugePotential B u x j -
    gaugePotential B u (positionStep x (i,true)) j

theorem contour_value (B : LinkValues n) (u x : Site n) (i : Fin 4) (j : Fin 3) :
    formPath B j u (axialContour u x i) = axialForm u B x i j := by
  rw [axialContour,form_append,contour_forward,back_value,form_append,route_disp]
  simp only [formPath,signedForm,↓reduceIte,add_zero,axialForm,gaugePotential]
  abel

theorem exact_axial (u x : Site n) (i : Fin 4) (j : Fin 3) :
    ∃ R : List (ℂ × LoopSlot n),
      R.length ≤ 136*(1+boxDist u x)^2 ∧
      (∀ v ∈ R, ‖v.1‖ ≤ 1 ∧ v.2.radius u ≤ 8*(1+boxDist u x)) ∧
      ∀ B, (R.map (slotValue B)).sum = axialForm u B x i j := by
  obtain ⟨R,h,q,e⟩ := axial_filling (closed_contour u x i) j
  have b := contour_length u x i
  refine ⟨R,?_,fun v w => ⟨(q v w).1,(q v w).2.trans (by omega)⟩,
    fun B => (e B).trans (contour_value B u x i j)⟩
  apply h.trans
  nlinarith only [b,Nat.pow_le_pow_left b 2,Nat.zero_le (boxDist u x)]
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.corner_order
#print axioms XuGap.MagneticGrid.order_form
#print axioms XuGap.MagneticGrid.axial_base_site
#print axioms XuGap.MagneticGrid.corner_unit
#print axioms XuGap.MagneticGrid.corner_value
#print axioms XuGap.MagneticGrid.period_value
#print axioms XuGap.MagneticGrid.lead_word
#print axioms XuGap.MagneticGrid.lead_reach
#print axioms XuGap.MagneticGrid.reach_box
#print axioms XuGap.MagneticGrid.corner_near
#print axioms XuGap.MagneticGrid.period_near
#print axioms XuGap.MagneticGrid.face_value
#print axioms XuGap.MagneticGrid.long_value
#print axioms XuGap.MagneticGrid.axial_filling
#print axioms XuGap.MagneticGrid.route_disp
#print axioms XuGap.MagneticGrid.position_near
#print axioms XuGap.MagneticGrid.contour_length
#print axioms XuGap.MagneticGrid.lifted_close
#print axioms XuGap.MagneticGrid.contour_forward
#print axioms XuGap.MagneticGrid.closed_contour
#print axioms XuGap.MagneticGrid.form_append
#print axioms XuGap.MagneticGrid.back_value
#print axioms XuGap.MagneticGrid.contour_value
#print axioms XuGap.MagneticGrid.exact_axial
