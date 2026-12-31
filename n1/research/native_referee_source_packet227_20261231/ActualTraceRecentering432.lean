import ChargeCalibration.LatticeTrace
import ChargeCalibration.Stress
import ChargeCalibration.Speed

/-! A weaker actual source boundary for U1.U05 trace calibration.
The common cutoff scalar may absorb the AP residual exactly. Only
the physical AP/P contrast of the remainder must tend to zero.
The stress polynomial, multiplier and two physical laws are fixed.
The already available CouplingRate upper bound converts a relative
coefficient limit to the additive matching required by LatticeTrace. -/
noncomputable section
namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

noncomputable def recenteredStencil (fam : CouplingFamily) (δ : ℝ) (i N : ℕ)
    (t : Stencil) : Stencil :=
  { t with scalar := t.scalar + (measurements fam δ i N t).errA }

theorem recentered_rows (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) (t : Stencil) :
    let t' := recenteredStencil fam δ i N t
    let w := measurements fam δ i N t
    let w' := measurements fam δ i N t'
    w'.x=w.x ∧ w'.θA=w.θA ∧ w'.θP=w.θP ∧
      w'.errA=0 ∧ w'.errP=w.errP-rat (fam.tr δ) i N*w.errA := by
  let t' := recenteredStencil fam δ i N t
  let w := measurements fam δ i N t
  let w' := measurements fam δ i N t'
  have hx:w'.x=w.x:=rfl
  have hA:w'.θA=w.θA:=rfl
  have hP:w'.θP=w.θP:=rfl
  have hs:w'.scalar=w.scalar+w.errA:=rfl
  have old:=measure_both fam δ i N t
  have new:=measure_both fam δ i N t'
  have ea:w'.errA=0:=by
    have ha0:=old.A
    have ha1:=new.A
    change -speed fam δ i N*markA (fam.tr δ) i N=w.x*w.θA+w.scalar+w.errA at ha0
    change -speed fam δ i N*markA (fam.tr δ) i N=w'.x*w'.θA+w'.scalar+w'.errA at ha1
    rw [hx,hA,hs] at ha1
    linear_combination ha0-ha1
  have ep:w'.errP=w.errP-rat (fam.tr δ) i N*w.errA:=by
    have hp0:=old.P
    have hp1:=new.P
    change -speed fam δ i N*markP (fam.tr δ) i N=
      w.x*w.θP+rat (fam.tr δ) i N*w.scalar+w.errP at hp0
    change -speed fam δ i N*markP (fam.tr δ) i N=
      w'.x*w'.θP+rat (fam.tr δ) i N*w'.scalar+w'.errP at hp1
    rw [hx,hP,hs] at hp1
    linear_combination hp0-hp1
  exact⟨hx,hA,hP,ea,ep⟩

/-- Only the combination measured by the common bare partition
contrast is needed. The recentering above upgrades it to the
collaborator's exact LatticeTrace type. -/
structure ContrastLatticeTrace (fam:CouplingFamily) (δ:ℝ) (i:ℕ) (k:ℕ→ℕ) (Θ:Stress) where
  stencil:ℕ→Stencil
  matching:Tendsto (fun l=>(stencil l).x+slopeFactor*speed fam δ i (k l)) atTop (𝓝 0)
  contrast:Tendsto (fun l=>
    (measurements fam δ i (k l) (stencil l)).errP-
      rat (fam.tr δ) i (k l)*(measurements fam δ i (k l) (stencil l)).errA) atTop (𝓝 0)
  diagonal:∀ μ,Tendsto (fun l=>
    stressDifference (fam.tr δ) i (k l) ((stencil l).T μ μ)) atTop (𝓝 (Θ μ μ).re)

def traceFromContrast {fam:CouplingFamily}{δ:ℝ}{i:ℕ}{k:ℕ→ℕ}{Θ:Stress}
    (H:ContrastLatticeTrace fam δ i k Θ):LatticeTrace fam δ i k Θ where
  stencil:=fun l=>recenteredStencil fam δ i (k l) (H.stencil l)
  matching:=H.matching
  negligibleA:=by
    have e:∀l,(measurements fam δ i (k l) (recenteredStencil fam δ i (k l) (H.stencil l))).errA=0:=
      fun l=>(recentered_rows fam δ i (k l) (H.stencil l)).2.2.2.1
    simpa only [e] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
  negligibleP:=by
    apply H.contrast.congr'
    exact Eventually.of_forall fun l=>(recentered_rows fam δ i (k l) (H.stencil l)).2.2.2.2.symm
  diagonal:=H.diagonal

theorem speed_upper {fam:CouplingFamily}{S:Disk fam} (h:CouplingRate S):
    ∃ C:ℝ,0≤C∧∀ δ∈Ioo fam.lo fam.hi,∀ i N,|speed fam δ i N|≤C:=by
  obtain⟨C,hC⟩:=h
  refine⟨max C 0,le_max_right _ _,?_⟩
  intro δ hδ i N
  have hm:=on_disk S (Ioo_subset_Icc_self hδ)
  have hd:=((hC i N).1.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex
  have hs:(fun t=>(fam.tr t).β i N)=ᶠ [𝓝 δ] (fun t:ℝ=>(S.b i N t).re):=by
    filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
    rw [S.b_eq i N t ht,Complex.ofReal_re]
  have e:speed fam δ i N=(deriv (S.b i N) (δ:ℂ)).re:=by
    simpa [speed] using (hd.congr_of_eventuallyEq hs).deriv
  rw [e]
  exact (Complex.abs_re_le_norm _).trans (((hC i N).2 _ hm).trans (le_max_left _ _))

/-- A relative coefficient limit is sufficient; no convergent bare
speed is introduced. The speed upper bound is already in CouplingRate. -/
theorem coefficient_from_ratio {fam:CouplingFamily}{S:Disk fam}{δ:ℝ}{i:ℕ}{k:ℕ→ℕ}
    (hc:CouplingRate S) (hδ:δ∈Ioo fam.lo fam.hi) (x:ℕ→ℝ)
    (hx:Tendsto (fun l=>x l/speed fam δ i (k l)) atTop (𝓝 (-slopeFactor))):
    Tendsto (fun l=>x l+slopeFactor*speed fam δ i (k l)) atTop (𝓝 0):=by
  obtain⟨C,hC,hupper⟩:=speed_upper hc
  obtain⟨b,hb,hfloor⟩:=speed_floor hc
  have hz (l:ℕ):speed fam δ i (k l)≠0:=(hb.trans_le (hfloor δ hδ i (k l))).ne'
  have he:=hx.add (tendsto_const_nhds:Tendsto (fun _:ℕ=>slopeFactor) atTop (𝓝 slopeFactor))
  rw [neg_add_cancel] at he
  have lim:=he.abs.const_mul C
  rw [abs_zero,mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ lim
  intro l
  rw [Real.norm_eq_abs,show x l+slopeFactor*speed fam δ i (k l)=
      speed fam δ i (k l)*(x l/speed fam δ i (k l)+slopeFactor) by
      field_simp [hz l] <;> ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (hupper δ hδ i (k l)) (abs_nonneg _)

#print axioms ChargeCalibration.recentered_rows
#print axioms ChargeCalibration.traceFromContrast
#print axioms ChargeCalibration.speed_upper
#print axioms ChargeCalibration.coefficient_from_ratio
end ChargeCalibration

namespace ChargeCalibration
open Filter Topology LatticeGap LatticeDag.Energy

/-- Once the actual same contact identity has supplied equal diagonal
stress contrasts, one scalar trace stencil suffices to supply all
four diagonal measurements. Off-diagonal representatives are not
used by LatticeTrace; choose zero. This is a literal decomposition of
the same raw trace rather than four independently fitted measurements. -/
def scalarTraceStencil (Q:Raw) (hQ:Q∈polyDim 8) (x b:ℝ):Stencil where
  T:=fun μ ν=>if μ=ν then (1/4:ℂ)•Q else 0
  dim := fun μ ν => by
    split
    · exact Submodule.smul_mem _ _ hQ
    · exact zero_mem _
  x:=x
  scalar:=b

theorem scalarTrace_sum (Q:Raw) (hQ:Q∈polyDim 8) (x b:ℝ):
    (∑μ,(scalarTraceStencil Q hQ x b).T μ μ)=Q:=by
  simp [scalarTraceStencil,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_smul_cast] <;> module

/-- Actual readField is real-linear on Raw physical insertions:
apply its literal oneProfile and value linearity, then divide by
the same AP denominator. -/
theorem readField_real_smul {n:ℕ}[NeZero n] (F:Law n) (a β r:ℝ) (Q:Raw):
    readField F a β ((r:ℂ)•Q)=r*readField F a β Q:=by
  unfold readField
  have e:oneProfile F a ((r:ℂ)•Q)=(r:ℂ)•oneProfile F a Q:=by
    unfold oneProfile
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    funext U
    simp only [Pi.smul_apply,map_smul,smul_smul]
    rw [mul_comm]
  rw [e,value_smul,mul_div_assoc]

theorem stressDifference_real_smul (tr:Trajectory) (i N:ℕ) (r:ℝ) (Q:Raw):
    stressDifference tr i N ((r:ℂ)•Q)=r*stressDifference tr i N Q:=by
  unfold stressDifference
  rw [readField_real_smul,readField_real_smul]
  ring

theorem scalarTrace_diagonal (tr:Trajectory) (i N:ℕ) (Q:Raw) (hQ:Q∈polyDim 8) (x b:ℝ) (μ:Fin 4):
    stressDifference tr i N ((scalarTraceStencil Q hQ x b).T μ μ)=
      (1/4:ℝ)*stressDifference tr i N Q:=by
  simp only [scalarTraceStencil,if_pos rfl]
  exact stressDifference_real_smul tr i N (1/4) Q

/-- Direct sufficient source: one actual raw scalar trace and its
physical contrast, one common coefficient and one common residual
contrast. The ContactLimit determines the diagonal isotropy. -/
structure ScalarTraceContrast (fam:CouplingFamily) (δ:ℝ) (i:ℕ) (k:ℕ→ℕ) (Θ:Stress) where
  Q:ℕ→Raw
  dim:∀l,Q l∈polyDim 8
  x b:ℕ→ℝ
  matching:Tendsto (fun l=>x l+slopeFactor*speed fam δ i (k l)) atTop (𝓝 0)
  contrast:Tendsto (fun l=>
    let t:=scalarTraceStencil (Q l) (dim l) (x l) (b l)
    (measurements fam δ i (k l) t).errP-rat (fam.tr δ) i (k l)*(measurements fam δ i (k l) t).errA) atTop (𝓝 0)
  total:Tendsto (fun l=>stressDifference (fam.tr δ) i (k l) (Q l)) atTop (𝓝 (stressTrace Θ))

def latticeTraceFromScalar {fam:CouplingFamily}{δ:ℝ}{i:ℕ}{k:ℕ→ℕ}{Θ:Stress}
    {a m r V:ℝ} (H:ScalarTraceContrast fam δ i k Θ) (C:ContactLimit a m r V Θ)
    (ha:0<a):LatticeTrace fam δ i k Θ :=
  traceFromContrast {
    stencil:=fun l=>scalarTraceStencil (H.Q l) (H.dim l) (H.x l) (H.b l)
    matching:=H.matching
    contrast:=H.contrast
    diagonal:=by
      intro μ
      have hs:=stress_values C ha
      have hd:∀μ,(Θ μ μ).re=(1/4:ℝ)*stressTrace Θ:=by
        intro μ
        rw [hs.1 μ μ,if_pos rfl,hs.2];ring
      simp_rw [scalarTrace_diagonal,hd μ]
      exact H.total.const_mul _ }

#print axioms ChargeCalibration.scalarTrace_sum
#print axioms ChargeCalibration.scalarTrace_diagonal
#print axioms ChargeCalibration.latticeTraceFromScalar
end ChargeCalibration
