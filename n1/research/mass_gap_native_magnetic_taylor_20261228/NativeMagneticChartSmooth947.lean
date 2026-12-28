import XuGap.NativeMagneticChart947
namespace XuGap.NativeMagneticChartSmooth947
noncomputable section
open Real Set Filter Topology
open scoped BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeChartPartition947 XuGap.NativeChartProduct947
open XuGap.NativeChartSample947 XuGap.NativeMagneticChart947 XuGap.MagneticSpin947

theorem integerPhase_contDiff (m n:ℕ) (a:Fin 4→ℤ) (k:ℕ∞):ContDiff ℝ k (integerPhase m n a):=by
  have hc (i:Fin 4):ContDiff ℝ k (fun x:Position=>(x i:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj i:Position→L[ℝ]ℝ).contDiff)
  have h (i:Fin 4) (r:ℤ):ContDiff ℝ k (fun x:Position=>fourier r (x i:UnitAddCircle)):=by
    have he : (fun x:Position=>fourier r (x i:UnitAddCircle)) = fun x=>Complex.exp (2*Real.pi*Complex.I*(r:ℂ)*(x i:ℂ)) :=by
      funext x
      rw [fourier_coe_apply]
      simp
    rw [he]
    exact (contDiff_const.mul (hc i)).cexp
  unfold integerPhase
  exact (h 1 _).mul (h 3 _)

/-- On a true centered chart away from its cut locus the native
integer lift is locally fixed. -/
theorem chartIndex_eventually_constant (c:Chart) (x:Position)
    (h:∀ i,(chartIndex c x i:ℝ)<x i-chartCenter (c i)+1/2) :
    ∀ᶠ y in 𝓝 x,chartIndex c y=chartIndex c x:=by
  have hE (i:Fin 4): ∀ᶠ y in 𝓝 x,chartIndex c y i=chartIndex c x i:=by
    let q (y:Position):ℝ:=y i-chartCenter (c i)+1/2
    have hqc:Continuous q:=((continuous_apply i).sub continuous_const).add continuous_const
    have hu : q x < (chartIndex c x i:ℝ)+1:=Int.lt_floor_add_one _
    have hq : q x∈Ioo (chartIndex c x i:ℝ) ((chartIndex c x i:ℝ)+1):=⟨h i,hu⟩
    filter_upwards [hqc.continuousAt (Ioo_mem_nhds hq.1 hq.2)] with y hy
    have hh:=Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩
    exact hh
  filter_upwards [Filter.eventually_all.mpr hE] with y hy
  exact funext hy

/-- At the actual lifted chart cut (halfway between adjacent
integer translates), the scalar cutoff is identically zero on
a neighborhood, because its gate support has radius 1/3. -/
theorem cutoff_eventually_zero_at_cut (c:Chart) (x:Position) (i:Fin 4)
    (h:(chartIndex c x i:ℝ)=x i-chartCenter (c i)+1/2):
    ∀ᶠ y in 𝓝 x,chartCutoff c y=0:=by
  let q (y:Position):ℝ:=1/2+Real.cos (2*Real.pi*(y i-chartCenter (c i)))
  have hc:Continuous q:=continuous_const.add (Real.continuous_cos.comp
    (continuous_const.mul ((continuous_apply i).sub continuous_const)))
  have he : x i-chartCenter (c i)=(chartIndex c x i:ℝ)-1/2:=by linarith
  have hcos : Real.cos (2*Real.pi*(x i-chartCenter (c i))) = -1:=by
    rw [he,show 2*Real.pi*((chartIndex c x i:ℝ)-1/2) =
      -Real.pi+(chartIndex c x i:ℝ)*(2*Real.pi) by ring]
    rw [Real.cos_add_int_mul_two_pi,Real.cos_neg,Real.cos_pi]
  have hq : q x<0:=by unfold q; rw [hcos]; norm_num
  have hN : ∀ᶠ y in 𝓝 x,q y<0:=hc.continuousAt (Iio_mem_nhds hq)
  filter_upwards [hN] with y hy
  have hzero : chartAxisCutoff (c i) (y i)=0:=by
    unfold chartAxisCutoff chartGate
    rw [expNegInvGlue.zero_of_nonpos hy.le,zero_div]
  unfold chartCutoff
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

def chargedChartTerm (m n:ℕ) (c:Chart) (w:Position→Spin) (x:Position):Spin :=
  (chartCutoff c x:ℂ) • (chartTransition m n c x • w (chartLift c x))

/-- Every reassembly term is smooth on the cover. The integer chart
selector is never differentiated at the cut: the actual cutoff
vanishes on a neighborhood there. Else the integer index is fixed
on a genuine open neighborhood, and the chart transport is smooth. -/
theorem chargedChartTerm_contDiff (m n:ℕ) (c:Chart) (w:Position→Spin) (k:ℕ∞) (hw:ContDiff ℝ k w):
    ContDiff ℝ k (chargedChartTerm m n c w):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h:∀ i,(chartIndex c x i:ℝ)<x i-chartCenter (c i)+1/2
  · let A:=chartIndex c x
    let y (z:Position):Position:=fun i=>z i-(A i:ℝ)
    have hy : ContDiff ℝ k y:=by
      exact contDiff_id.sub contDiff_const
    let g (z:Position):Spin:=(chartCutoff c z:ℂ) • (integerPhase m n A (y z) • w (y z))
    have hph:ContDiff ℝ k (fun z:Position=>integerPhase m n A (y z)):=(integerPhase_contDiff m n A k).comp hy
    have hw':ContDiff ℝ k (fun z:Position=>w (y z)):=hw.comp hy
    let B : ℂ→L[ℝ](Spin→L[ℝ]Spin):=(ContinuousLinearMap.lsmul ℂ ℂ : ℂ→L[ℂ]Spin→L[ℂ]Spin).bilinearRestrictScalars ℝ
    have hsm:ContDiff ℝ k (fun z:Position=>integerPhase m n A (y z) • w (y z)):=(B.contDiff.comp hph).clm_apply hw'
    have hcut:ContDiff ℝ k (fun z:Position=>(chartCutoff c z:ℂ)):=Complex.ofRealCLM.contDiff.comp (chartCutoff_contDiff c k)
    have hg:ContDiff ℝ k g:=(B.contDiff.comp hcut).clm_apply hsm
    have heq : chargedChartTerm m n c w=ᶠ[𝓝 x]g:=by
      filter_upwards [chartIndex_eventually_constant c x h] with z hz
      have hL:chartLift c z=y z:=by
        rw [chartLift_eq,hz]
      simp [chargedChartTerm,chartTransition,g,hL,hz,A]
    exact hg.contDiffAt.congr_of_eventuallyEq heq
  · push_neg at h
    obtain ⟨i,hi⟩:=h
    have hle : (chartIndex c x i:ℝ)≤x i-chartCenter (c i)+1/2:=Int.floor_le _
    have he:=le_antisymm hle hi
    have hzero:chargedChartTerm m n c w=ᶠ[𝓝 x](0:Position→Spin):=by
      filter_upwards [cutoff_eventually_zero_at_cut c x i he] with y hy
      simp [chargedChartTerm,hy]
    exact (contDiff_const.contDiffAt : ContDiffAt ℝ k (0:Position→Spin) x).congr_of_eventuallyEq hzero

theorem chargedReassemble_contDiff (m n:ℕ) (w:Chart→Position→Spin) (k:ℕ∞)
    (hw:∀ c,ContDiff ℝ k (w c)):ContDiff ℝ k (chargedReassemble m n w):=by
  unfold chargedReassemble
  exact ContDiff.sum (fun c _=>chargedChartTerm_contDiff m n c (w c) k (hw c))

end
end XuGap.NativeMagneticChartSmooth947
#print axioms XuGap.NativeMagneticChartSmooth947.integerPhase_contDiff
#print axioms XuGap.NativeMagneticChartSmooth947.chartIndex_eventually_constant
#print axioms XuGap.NativeMagneticChartSmooth947.cutoff_eventually_zero_at_cut
#print axioms XuGap.NativeMagneticChartSmooth947.chargedChartTerm_contDiff
#print axioms XuGap.NativeMagneticChartSmooth947.chargedReassemble_contDiff
