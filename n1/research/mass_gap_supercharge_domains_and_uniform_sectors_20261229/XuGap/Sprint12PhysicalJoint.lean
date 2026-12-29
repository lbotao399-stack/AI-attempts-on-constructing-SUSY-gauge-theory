import XuGap.Sprint12PhysicalTransfer

/-!
# Polarized graph identity and the joint kernel

The identity is on two independent inputs in the common form domain.
It does not apply two unbounded charges successively to a form vector.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (A : Superalgebra D)

theorem corePolarization (x y : D) :
    (∑ k : Index, ⟪realQ A k x,realQ A k y⟫_ℂ) = 8 * ⟪x,A.P 0 y⟫_ℂ := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, (2 : ℂ) * ⟪x,(A.Q i * A.bar i + A.bar i * A.Q i) y⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_bool, realQ, Bool.false_eq_true, if_false, if_true,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, A.adj, A.adj_bar, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← inner_sum, ← LinearMap.sum_apply, A.trace,
        LinearMap.smul_apply,inner_smul_right]
      ring

variable [CompleteSpace H] {P : ℝ → H →L[ℂ] H} (r : EnergyCut (A.P 0) P)

include r in
theorem recoverChiral {x : H} {y : Index → H} (h : column A x y) (i : Fin 2) :
    (x,(1/2:ℂ) • (y (i,false) - Complex.I • y (i,true))) ∈ (op (A.Q i)).closure.graph ∧
    (x,(1/2:ℂ) • (y (i,false) + Complex.I • y (i,true))) ∈
      (op (A.Q i)).closure.adjoint.graph := by
  rw [(chiralAdjoints A r i).1,(chiralPair A r i).graph_iff,(chiralPair A r i).flip.graph_iff]
  constructor <;> intro n <;>
    simp only [map_smul,map_sub,map_add, (realPair A r (i,false)).graphCut (h (i,false)) n,
      (realPair A r (i,true)).graphCut (h (i,true)) n, realQ, Bool.false_eq_true,
      if_false,if_true,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
      Submodule.coe_smul,Submodule.coe_sub,Submodule.coe_add,smul_smul,Complex.I_mul_I] <;>
    module

variable (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))
include g

theorem polarized {x x' z z' : H} {y y' : Index → H}
    (h : column S x y) (h' : column S x' y')
    (hz : (x,z) ∈ (half T).graph) (hz' : (x',z') ∈ (half T).graph) :
    (∑ k, ⟪y k,y' k⟫_ℂ) = 8 * ⟪z,z'⟫_ℂ := by
  have a : Tendsto (fun n : ℕ => ∑ k, ⟪T.cut n (y k),T.cut n (y' k)⟫_ℂ) atTop
      (𝓝 (∑ k, ⟪y k,y' k⟫_ℂ)) :=
    tendsto_finset_sum _ fun k _ => (T.cut_tendsto (y k)).inner (T.cut_tendsto (y' k))
  have b : Tendsto (fun n : ℕ => 8 * ⟪T.cut n z,T.cut n z'⟫_ℂ) atTop
      (𝓝 (8 * ⟪z,z'⟫_ℂ)) := ((T.cut_tendsto z).inner (T.cut_tendsto z')).const_mul _
  refine tendsto_nhds_unique (a.congr' ?_) b
  filter_upwards with n
  simp_rw [fun k => (realPair S g.cutoff k).graphCut (h k) n,
    fun k => (realPair S g.cutoff k).graphCut (h' k) n]
  rw [(halfGraph T x z).mp hz n,(halfGraph T x' z').mp hz' n,rootHermitian,rootSquare]
  refine (corePolarization S (cut g.cutoff n x) (cut g.cutoff n x')).trans ?_
  change 8 * ⟪T.cut n x,(S.P 0 (cut g.cutoff n x') : H)⟫_ℂ = _
  rw [timeOnCut T S g, (T.cut_band n).hermitian, ← ContinuousLinearMap.mul_apply,
    T.cut_HP,min_self]

theorem kernel (x : H) : column S x 0 ↔ T.cut 0 x = x := by
  constructor
  · intro hx
    have ha := (halfDomain T S g x).mpr ((columnDomain S g.cutoff x).mp ⟨_,hx⟩)
    obtain ⟨z,hz⟩ := LinearPMap.mem_domain_iff.mp ha
    have h := halfCost T S g hx hz
    have eq : z = 0 := by
      simp only [Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        Finset.sum_const_zero] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    subst z
    have hzero := (halfSquare T S g x 0).mp ⟨0,hz,(half T).graph.zero_mem⟩
    have hg := (energyPair T S g).graphCut hzero
    apply g.cutoff.right 0 le_rfl
    intro e he
    have hfix (n : ℕ) : T.cut e (T.cut n x) = T.cut n x := by
      let u := cut g.cutoff n x
      have h0 : (S.P 0 u : H) = 0 := (hg n).symm.trans (map_zero _)
      have a := g.cutoff.high e he.le u
      rw [h0,map_zero,sub_zero,norm_zero] at a
      have nn := nonpos_of_mul_nonpos_right a he
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp nn)).symm
    exact tendsto_nhds_unique ((T.cut e).continuous.continuousAt.tendsto.comp
      (T.cut_tendsto x)) ((T.cut_tendsto x).congr' (Eventually.of_forall fun n => (hfix n).symm))
  · intro hx k
    let u := g.cutoff.core (E := 0) le_rfl x
    have hz : S.P 0 u = 0 := by
      have h := g.cutoff.low 0 le_rfl u (g.cutoff.core_fixed le_rfl x)
      rw [zero_mul] at h
      exact norm_le_zero_iff.mp h
    have hv : realQ S k u = 0 := by
      obtain ⟨a,b⟩ := S.vacuum u hz k.1
      unfold realQ
      split <;> simp [a,b]
    have hv' : (u : H) = x := hx
    have t := LinearPMap.le_graph_of_le (op (realQ S k)).le_closure
      ((op (realQ S k)).mem_graph u)
    change ((u : H),(realQ S k u : H)) ∈ _ at t
    rw [hv',hv,Submodule.coe_zero] at t
    exact t

theorem fixed {x : H} (h : column S x 0) (a : FourMomentum) : T.U a x = x :=
  T.fixed_of_ground ((kernel T S g x).mp h) a

end XuGap.Sprint12

#print axioms XuGap.Sprint12.corePolarization
#print axioms XuGap.Sprint12.recoverChiral
#print axioms XuGap.Sprint12.polarized
#print axioms XuGap.Sprint12.kernel
#print axioms XuGap.Sprint12.fixed
