import ChargeLimit.HeatClockRead

/-! A compact rectangle within the ordered chamber has a common
positive heat split after shrinking around each configuration. This
also treats orders zero and one, where there is no gap to check. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

open Ordered Tubes Metric
variable {k : ℕ} {e : ℝ} {x : Points k} {f : Fin k → Test}

def room (k : ℕ) : Set (ℝ × Points k) :=
  {p | ∀ i j, i < j → p.1 + p.1 < p.2 i 3 - p.2 j 3}

lemma room_open (k : ℕ) : IsOpen (room k) := by
  simp only [room,setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_fst.add continuous_fst) (by fun_prop)

def Mask (f : Fin k → Test) :=
  (∀ i, HasCompactSupport (⇑(f i))) ∧ ∃ e, Apart e f

lemma mask_exists (hx : x ∈ chamber k) :
    ∃ (g : Fin k → Test) (U : Set (Points k)), Mask g ∧ IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, packet g y = 1 := by
  have hc : Continuous fun e : ℝ => (e,x) := continuous_id.prodMk continuous_const
  have h0 : ((0:ℝ),x) ∈ room k := by
    intro i j hij
    rw [zero_add]
    exact sub_pos.mpr (hx i j hij)
  have hp := (hc.tendsto 0).eventually ((room_open k).eventually_mem h0)
  obtain ⟨e,he,hm⟩ := (eventually_scale.and (nhdsWithin_le_nhds hp)).exists
  have hd : Continuous fun y : Points k => (e,y) := continuous_const.prodMk continuous_id
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hd.tendsto x).eventually ((room_open k).eventually_mem hm))
  let b (i : Fin k) : ContDiffBump (x i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g (i : Fin k) : Test :=
    ((b i).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b i).contDiff)
  have hB (i) : tsupport (g i) ⊆ closedBall (x i) r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have h : y ∈ Function.support (b i) := Complex.ofReal_ne_zero.mp hy
    rw [(b i).support_eq] at h
    exact ball_subset_closedBall h
  refine ⟨g,ball x (r/2),⟨fun i => (b i).hasCompactSupport.comp_left
    (g:=Complex.ofReal) (by simp),e,he,?_⟩,isOpen_ball,mem_ball_self (half_pos hr),?_⟩
  · intro y hy
    have h : y ∈ closedBall x r :=
      mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr fun i => mem_closedBall.mp (hB i (hy i)))
    exact hu h
  · intro y hy
    exact Finset.prod_eq_one fun i _ => (congrArg Complex.ofReal ((b i).one_of_mem_closedBall
      (mem_closedBall.mpr ((dist_le_pi_dist y x i).trans (mem_ball.mp hy).le)))).trans
        Complex.ofReal_one

def multiply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : 𝓢(V,ℂ)) :=
  SchwartzMap.smulLeftCLM ℂ (⇑u)

lemma multiply_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : 𝓢(V,ℂ)) (x : V) : multiply u v x = u x * v x :=
  SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth v x

lemma multiply_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : 𝓢(V,ℂ)) : tsupport (multiply u v) ⊆ tsupport u ∩ tsupport v := by
  apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  intro x hx
  rw [Function.mem_support,multiply_apply] at hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx),subset_tsupport _ (right_ne_zero_of_mul hx)⟩

lemma Mask.mul (hf : Mask f) (g : Fin k → Test) : Mask (fun i => multiply (f i) (g i)) := by
  obtain ⟨hc,e,he,h⟩ := hf
  have hs (i) := (multiply_support (f i) (g i)).trans inter_subset_left
  exact ⟨fun i => (hc i).of_isClosed_subset (isClosed_tsupport _) (hs i),
    e,he,fun y hy => h y (fun i => hs i (hy i))⟩

lemma Mask.ordered (hf : Mask f) : TimeOrdered (packetTest f) :=
  hf.2.choose_spec.ordered hf.1

end ChargeLimit.Heat
