import PlaneTransfer
import Boundary

/-! # Reflection of the physical raw gluino sources

The Fock reflection interchanges creators and erasers. Since the
coefficient of an eraser in a raw field is linear, the reflected
one-particle coefficient is i J U conjugate(v). Products keep their
original order. The seam sign is supplied by the actual reflection frame.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {n : Type*} [LinearOrder n] [Fintype n] {J : Op n} {U : UNI n}

theorem theta_creators (U : UNI n) (v : n → ℂ) :
    theta U (creators v) = (-Complex.I) • erasers (star (U.val *ᵥ v)) := by
  rw [erasers_eq,star_star]
  exact theta_upV U (WithLp.toLp 2 v)

theorem theta_erasers (U : UNI n) (v : n → ℂ) :
    theta U (erasers v) = Complex.I • creators (U.val *ᵥ star v) := by
  rw [erasers_eq]
  exact theta_downV U (WithLp.toLp 2 (star v))

omit [LinearOrder n] in
private theorem conjugate_mulVec (A : Op n) (v : n → ℂ) :
    star (A *ᵥ v) = cc A *ᵥ star v := by
  funext i
  simp only [Pi.star_apply,Matrix.mulVec,dotProduct,star_sum,star_mul',cc_apply]

theorem theta_raw (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hr : cc J = J)
    (hu : congrC U J = J) (v : n → ℂ) :
    theta U (raw J v) = raw J (Complex.I • (J *ᵥ U.val *ᵥ star v)) := by
  have e := congr_product U J
  rw [hu] at e
  change J * cc U.val = U.val * J at e
  have k := congrArg cc e
  rw [cc_mul,cc_mul,cc_cc,hr] at k
  have h : star (U.val *ᵥ J *ᵥ v) = J *ᵥ U.val *ᵥ star v := by
    rw [conjugate_mulVec,conjugate_mulVec,hr,mulVec_mulVec,mulVec_mulVec,k]
  rw [Occupied.raw_apply,theta_sub,theta_creators,theta_erasers,h,Occupied.raw_apply,mulVec_smul,
    mulVec_mulVec _ J J,square_neg hs ho,neg_mulVec,one_mulVec,
    map_smul,map_neg,map_smul,neg_smul,smul_neg]
  abel

variable {N : ℕ+} (cut : Lattice N)

theorem physical_theta_raw (v : Component N → ℂ) :
    theta (reflectionUnit cut) (raw (physicalJ N) v) =
      raw (physicalJ N) (Complex.I • (physicalJ N *ᵥ reflectionMatrix cut *ᵥ star v)) := by
  have hr : cc (physicalJ N) = physicalJ N := by
    ext i j
    rw [cc_apply]
    exact congrFun (congrFun (physicalJ_real N) i) j
  exact theta_raw (physicalJ_skew N) (physicalJ_orthogonal N) hr (reflectionUnit_pair cut) v

theorem physical_theta_vector (v : Component N → ℂ) :
    theta (reflectionUnit cut)
        (rawSource (physicalJ N) (physicalJ_skew N) (ExteriorAlgebra.ι ℂ v)) =
      rawSource (physicalJ N) (physicalJ_skew N)
        (ExteriorAlgebra.ι ℂ (Complex.I • (physicalJ N *ᵥ reflectionMatrix cut *ᵥ star v))) := by
  rw [raw_vector,raw_vector,physical_theta_raw]

theorem timeComponent_twice (p : Component N) :
    timeComponent (mirrorEquiv N) (timeComponent (mirrorEquiv N) p) = p := by
  obtain ⟨x,s,a⟩ := p
  change (coarseMirror (coarseMirror x),timeSpin (timeSpin s),a) = (x,s,a)
  rw [coarseMirror_twice]
  fin_cases s <;> rfl

theorem reflectionMatrix_single (p : Component N) :
    reflectionMatrix cut *ᵥ Pi.single p 1 =
      reflectionSign cut (timeComponent (mirrorEquiv N) p) •
        Pi.single (timeComponent (mirrorEquiv N) p) 1 := by
  rw [mulVec_single_one]
  funext q
  change reflectionMatrix cut q p = _
  have e : timeComponent (mirrorEquiv N) q = p ↔ q = timeComponent (mirrorEquiv N) p := by
    nth_rw 1 [← timeComponent_twice p]
    exact Equiv.apply_eq_iff_eq _
  simp only [reflectionMatrix,Matrix.of_apply,Pi.smul_apply,Pi.single_apply,e,smul_eq_mul]
  split
  · subst q
    rw [mul_one]
  · rw [mul_zero]

theorem physicalJ_time_single (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    physicalJ N *ᵥ Pi.single (x,timeSpin s,a) 1 =
      realForm (Fin.rev s) (timeSpin s) • Pi.single (x,Fin.rev s,a) 1 := by
  rw [mulVec_single_one]
  funext ⟨y,t,b⟩
  change physicalJ N (y,t,b) (x,timeSpin s,a) = _
  simp only [physicalJ,onSpin,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
    Prod.mk.injEq,Matrix.one_apply]
  by_cases hx : y = x
  · subst y
    by_cases ha : b = a
    · subst b
      fin_cases s <;> fin_cases t <;> simp [realForm,timeSpin,Fin.rev]
    simp [ha]
  simp [hx]

def reflectedGluino (p : Component N) : Grassmann N :=
  (Complex.I * reflectionSign cut (timeComponent (mirrorEquiv N) p) *
    realForm (Fin.rev p.2.1) (timeSpin p.2.1)) •
      gluino (coarseMirror p.1,Fin.rev p.2.1,p.2.2)

theorem physical_theta_gluino (p : Component N) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (gluino p)) =
      rawSource (physicalJ N) (physicalJ_skew N) (reflectedGluino cut p) := by
  have e : star (Pi.single p 1 : Component N → ℂ) = Pi.single p 1 := by
    funext q
    simp [Pi.single_apply,apply_ite star]
  rw [gluino,physical_theta_vector,e,reflectionMatrix_single,mulVec_smul]
  obtain ⟨x,s,a⟩ := p
  rw [timeComponent_apply,physicalJ_time_single]
  apply congrArg (rawSource (physicalJ N) (physicalJ_skew N))
  rw [smul_smul,smul_smul,map_smul]
  rfl

theorem physical_theta_word (l : List (Component N)) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (word l)) =
      rawSource (physicalJ N) (physicalJ_skew N) ((l.map (reflectedGluino cut)).prod) := by
  induction l with
  | nil => simp [word,theta_one]
  | cons p l ih =>
    rw [show word (p :: l) = gluino p * word l from rfl,List.map_cons,List.prod_cons,
      map_mul,theta_mul,physical_theta_gluino,ih,map_mul]

theorem physical_theta_combination {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (l : ι → List (Component N)) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (∑ i ∈ s, c i • word (l i))) =
      rawSource (physicalJ N) (physicalJ_skew N)
        (∑ i ∈ s, star (c i) • ((l i).map (reflectedGluino cut)).prod) := by
  simp only [map_sum,map_smul,theta_sum,theta_smul,physical_theta_word]

theorem raw_single_sector {S : Finset n} {p : n} (hc : Commute (cutM S) J) (hp : p ∈ S) :
    Sector S true (raw J (Pi.single p 1)) := by
  have hu : creators (J *ᵥ Pi.single p 1) = create (acts J (basisKet p)) := by
    rw [mulVec_single_one,create_def]
    simp only [basis_act]
    rfl
  have hd : erasers (Pi.single p 1) = takeF p := by
    simp [erasers,Pi.single_apply,ite_smul]
  rw [Occupied.raw_apply,hu,hd,sub_eq_add_neg,← neg_one_smul ℂ (takeF p)]
  apply Sector.add
  · apply Sector.makeP
    rw [← act_mul,hc.eq,act_mul,cut_basis,if_pos hp]
  · exact (Sector.down p hp).scale _

theorem raw_gluino_sector {p : Component N} (h : p ∈ timeSide N) :
    Sector (timeSide N) true (rawSource (physicalJ N) (physicalJ_skew N) (gluino p)) := by
  rw [gluino,raw_vector]
  exact raw_single_sector (timeSide_commute N realForm) h

theorem raw_word_sector (l : List (Component N)) (h : ∀ p ∈ l, p ∈ timeSide N) :
    Sector (timeSide N) (decide (l.length % 2 = 1))
      (rawSource (physicalJ N) (physicalJ_skew N) (word l)) := by
  induction l with
  | nil =>
    rw [show word ([] : List (Component N)) = 1 from rfl,map_one]
    exact Sector.one
  | cons p l ih =>
    have hb : decide ((l.length+1) % 2 = 1) =
        Bool.xor true (decide (l.length % 2 = 1)) := by
      by_cases e : l.length % 2 = 1
      · simp [e,show (l.length+1) % 2 ≠ 1 by omega]
      · simp [e,show (l.length+1) % 2 = 1 by omega]
    rw [List.length_cons,hb,show word (p :: l) = gluino p * word l from rfl,map_mul]
    exact (raw_gluino_sector (h p (List.mem_cons_self ..))).mul
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem raw_combination_sector {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (l : ι → List (Component N)) (b : Bool)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b) :
    Sector (timeSide N) b (rawSource (physicalJ N) (physicalJ_skew N)
      (∑ i ∈ s, c i • word (l i))) := by
  rw [map_sum]
  apply Sector.sumS
  intro i hi
  rw [map_smul,← hb i hi]
  exact (raw_word_sector (l i) (hs i hi)).scale _

/-- The spin factor in the Paper convention is −i C γ₃. -/
theorem reflectedGluino_apply (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    reflectedGluino cut (x,s,a) =
      (-Complex.I * (chargeConj * gamma 3) (Fin.rev s) s *
        Mir.edging cut (mirrorCut cut) x * seamOrientation cut) •
          gluino (coarseMirror x,Fin.rev s,a) := by
  have h : (chargeConj * gamma 3) (Fin.rev s) s =
      timeSign (timeSpin s) * realForm (Fin.rev s) (timeSpin s) := by
    fin_cases s <;> simp [timeSign,timeSpin,Fin.rev,realForm,chargeConj,gamma,
      Matrix.mul_apply,Fin.sum_univ_four]
  rw [reflectedGluino,timeComponent_apply,reflectionSign,h]
  change (Complex.I * (-timeSign (timeSpin s) *
    Mir.edging cut (mirrorCut cut) (coarseMirror (coarseMirror x)) * seamOrientation cut) *
      realForm (Fin.rev s) (timeSpin s)) • gluino (coarseMirror x,Fin.rev s,a) = _
  rw [coarseMirror_twice]
  congr 1
  ring

open YM.CF.Reflect
variable {ι D : Type*} [TopologicalSpace D] [CompactSpace D]
variable (s : Finset ι) (l : ι → List (Component N)) (c : ι → C(D, ℂ))

def raw_combination_box : CBox D (Component N) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun X =>
    rawSource (physicalJ N) (physicalJ_skew N) (∑ i ∈ s, c i X • word (l i)),by
      simp only [map_sum,map_smul]
      exact continuous_finsetSum _ fun i _ => (c i).continuous.smul continuous_const⟩

theorem raw_combination_hut (b : Bool)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b) :
    Hut (timeSide N) b (raw_combination_box s l c) :=
  fun X => raw_combination_sector s (fun i => c i X) l b hs hb

theorem raw_combination_tile (b : Bool) (X Y : D) :
    rawSource (physicalJ N) (physicalJ_skew N)
      (chord b • ((∑ i ∈ s, star (c i Y) • ((l i).map (reflectedGluino cut)).prod) *
        (∑ i ∈ s, c i X • word (l i)))) =
      chord b • (theta (reflectionUnit cut) (raw_combination_box s l c Y) *
        raw_combination_box s l c X) := by
  rw [map_smul,map_mul,← physical_theta_combination cut s (fun i => c i Y) l]
  rfl

end
end Paper.Reflection
