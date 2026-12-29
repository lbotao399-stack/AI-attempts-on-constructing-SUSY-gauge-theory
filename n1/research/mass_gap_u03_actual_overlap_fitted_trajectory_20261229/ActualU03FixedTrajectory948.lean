import Mathlib

/-! Original overlap (122.1) simultaneous fit in the actual trial
vector. Stationary increments and coupled correction functions kept
as source input; no replacement flow. -/
noncomputable section
namespace XuGap.ActualU03FixedTrajectory948
open scoped BigOperators NNReal
open Set Function

abbrev Trial (N:ℕ):Type := Fin (N+1)→ℂ

def centers (x:ℂ) (m:ℕ→ℂ) (s:ℕ):ℂ := x-∑ j∈Finset.range s,m j

def phi {N:ℕ} (c:Fin (N+1)→ℂ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ) (b:Trial N):Trial N :=
  fun s=>c s+δ+∑ j∈Finset.range s.val,Δ b j

def box {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ):Set (Trial N) :=
  {b|∀ s,‖b s-c s‖≤r s}

theorem box_closed {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ):IsClosed (box c r) := by
  unfold box
  have h : {b:Trial N|∀ s,‖b s-c s‖≤r s}=⋂ s:Fin (N+1),{b:Trial N|‖b s-c s‖≤r s} := by ext; simp
  rw [h]
  exact isClosed_iInter (fun s=>isClosed_le ((continuous_apply s).sub continuous_const |>.norm) continuous_const)

theorem phi_self {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (d:ℕ→ℝ) (hδ:‖δ‖≤r 0/8) (hr:∀ s,r 0≤r s)
    (hΔ:∀ b∈box c r,∀ j<N,‖Δ b j‖≤d j)
    (hd:∀ s:Fin (N+1),∑ j∈Finset.range s.val,d j≤(r s-r 0)/4) :
    MapsTo (phi c δ Δ) (box c r) (box c r) := by
  intro b hb s
  have hbound : ‖∑ j∈Finset.range s.val,Δ b j‖≤(r s-r 0)/4 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj=>hΔ b hb j (by
      have e:=Finset.mem_range.mp hj; omega))).trans (hd s))
  have he : phi c δ Δ b s-c s=δ+∑ j∈Finset.range s.val,Δ b j := by unfold phi; abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith [hr s,norm_nonneg δ])

theorem phi_lip {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (w:ℕ→ℝ) (hw:∀ s:Fin (N+1),∑ j∈Finset.range s.val,w j≤1/400)
    (hLip:∀ b∈box c r,∀ b'∈box c r,∀ j<N,‖Δ b j-Δ b' j‖≤w j*‖b-b'‖) :
    ∀ b∈box c r,∀ b'∈box c r,‖phi c δ Δ b-phi c δ Δ b'‖≤(1/400:ℝ)*‖b-b'‖ := by
  intro b hb b' hb'
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  have he : (phi c δ Δ b-phi c δ Δ b') s=∑ j∈Finset.range s.val,(Δ b j-Δ b' j) := by
    simp [phi,Finset.sum_sub_distrib]
  rw [he]
  calc
    _≤∑ j∈Finset.range s.val,‖Δ b j-Δ b' j‖:=norm_sum_le _ _
    _≤∑ j∈Finset.range s.val,w j*‖b-b'‖:=Finset.sum_le_sum (fun j hj=>hLip b hb b' hb' j (by have e:=Finset.mem_range.mp hj; omega))
    _≤_:=(by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hw s) (norm_nonneg _))

theorem fixed_fit {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (hr:∀ s,0≤r s)
    (hself:MapsTo (phi c δ Δ) (box c r) (box c r))
    (hlip:∀ b∈box c r,∀ b'∈box c r,‖phi c δ Δ b-phi c δ Δ b'‖≤(1/400:ℝ)*‖b-b'‖) :
    ∃! b, b∈box c r ∧ phi c δ Δ b=b := by
  let S:=box c r
  have hcl:IsClosed S:=box_closed c r
  letI : CompleteSpace S:=hcl.completeSpace_coe
  have hc:c∈S:=by intro s; simpa using hr s
  letI : Nonempty S:=⟨⟨c,hc⟩⟩
  let f:S→S := fun b=>⟨phi c δ Δ b,hself b.property⟩
  have hcon:ContractingWith (1/400:ℝ≥0) f := by
    refine ⟨by exact_mod_cast (show (1/400:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro b b'
    change dist (phi c δ Δ b.val) (phi c δ Δ b'.val)≤_ * dist b.val b'.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    exact hlip b.val b.property b'.val b'.property
  let p:=ContractingWith.fixedPoint f hcon
  have hf: f p=p := hcon.fixedPoint_isFixedPt.eq
  refine ⟨p.val,⟨p.property,congrArg Subtype.val hf⟩,?_⟩
  intro b hb
  have hb' : IsFixedPt f (⟨b,hb.1⟩:S):=Subtype.ext hb.2
  exact congrArg Subtype.val (hcon.fixedPoint_unique hb')

end XuGap.ActualU03FixedTrajectory948
end
#print axioms XuGap.ActualU03FixedTrajectory948.phi_self
#print axioms XuGap.ActualU03FixedTrajectory948.phi_lip
#print axioms XuGap.ActualU03FixedTrajectory948.fixed_fit
