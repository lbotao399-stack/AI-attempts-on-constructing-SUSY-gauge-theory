import Step05ActualNativeGaugeOrbitFineLog432

/-! The true outgoing coarse gauge orbit of the compact centered
frame: left multiply by the same coarse gauge group that transforms
the outgoing link. Its original compact chart near identity has
velocity q+χ and exactly recovers this group product. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix ContDiff Topology BigOperators
open Filter
variable {m:ℕ}[NeZero m]

def rawTopNativeCoarseGaugeFrame432(χ q:Site m×Fin 3→ℝ)(s:ℝ)(y:Site m):SU2:=
  rawTopNativeGaugeCurve432 q s y*actualFrameExpGroup (fun c=>s*χ (y,c))

def rawTopNativeCoarseGaugeFrameLog432(χ q:Site m×Fin 3→ℝ)(s:ℝ):Site m×Fin 3→ℝ:=
  fun p=>actualOldCompactLogVector432 (rawTopNativeCoarseGaugeFrame432 χ q s p.1) p.2

theorem rawTopNativeCoarseGaugeFrameZero432(χ q:Site m×Fin 3→ℝ)(y:Site m):
    rawTopNativeCoarseGaugeFrame432 χ q 0 y=1:=by
  simp only [rawTopNativeCoarseGaugeFrame432,rawTopNativeGaugeCurve432,zero_mul]
  change actualFrameExpGroup (0:Fin 3→ℝ)*actualFrameExpGroup (0:Fin 3→ℝ)=1
  rw [actualOldFrameExpZero432,mul_one]

theorem rawTopNativeCoarseGaugeFrameEntrySmooth432(χ q:Site m×Fin 3→ℝ)(y:Site m):
    ∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (rawTopNativeCoarseGaugeFrame432 χ q s y) i j) 0:=by
  intro i j
  unfold rawTopNativeCoarseGaugeFrame432 rawTopNativeGaugeCurve432
  apply rawTopGroupProductEntrySmoothAt432
  · intro i j;apply rawTopGroupExpEntrySmoothAt432;fun_prop
  · intro i j;apply rawTopGroupExpEntrySmoothAt432;fun_prop

theorem rawTopNativeCoarseGaugeFrameLogSmooth432(χ q:Site m×Fin 3→ℝ):
    ContDiffAt ℝ ⊤ (rawTopNativeCoarseGaugeFrameLog432 χ q) 0:=by
  apply contDiffAt_pi.2
  intro p
  exact (contDiffAt_pi.1 (actualOldCompactLogSmoothAtIdentity432 0
    (fun s=>rawTopNativeCoarseGaugeFrame432 χ q s p.1) (rawTopNativeCoarseGaugeFrameZero432 χ q p.1)
    (rawTopNativeCoarseGaugeFrameEntrySmooth432 χ q p.1))) p.2

theorem rawTopNativeCoarseGaugeFrameLogDerivative432(χ q:Site m×Fin 3→ℝ):
    HasDerivAt (rawTopNativeCoarseGaugeFrameLog432 χ q) (q+χ) 0:=by
  apply hasDerivAt_pi.2
  intro p
  let u:=fun s=>rawTopNativeCoarseGaugeFrame432 χ q s p.1
  have h0:u 0=1:=rawTopNativeCoarseGaugeFrameZero432 χ q p.1
  have hu:=rawTopNativeCoarseGaugeFrameEntrySmooth432 χ q p.1
  have hl:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hu
  let f:=fun s:ℝ=>actualFrameExpGroup (fun c=>s*q (p.1,c))
  let g:=fun s:ℝ=>actualFrameExpGroup (fun c=>s*χ (p.1,c))
  -- The compact logarithm derivative and quaternion derivative agree.
  have he:(fun s=>u s)=fun s=>f s*g s:=rfl
  have hf0:f 0=1:=by
    simp only [f,zero_mul]
    exact actualOldFrameExpZero432
  have hg0:g 0=1:=by
    simp only [g,zero_mul]
    exact actualOldFrameExpZero432
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (g s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hread:deriv (fun s=>actualOldQuaternionRead432 (u s)) 0=fun c=>q (p.1,c)+χ (p.1,c):=by
    change deriv (fun s=>actualOldQuaternionRead432 (f s*g s)) 0=_
    rw [actualOldQuaternionReadDerivativeProd432 f g hf0 hg0 hf hg]
    have h(a:Fin 3→ℝ):deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•a))) 0=a:=by
      rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
      simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const a).deriv
    change deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•fun c=>q (p.1,c)))) 0+
      deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•fun c=>χ (p.1,c)))) 0=_
    rw [h,h]
    rfl
  have hh:HasDerivAt (fun s=>actualOldCompactLogVector432 (u s)) (fun c=>q (p.1,c)+χ (p.1,c)) 0:=by
    rw [←hread,←actualOldCompactLogReadDerivative432 u h0 hu]
    exact (hl.differentiableAt (by simp)).hasDerivAt
  exact hasDerivAt_pi.1 hh p.2

theorem rawTopNativeCoarseGaugeFrameLogExact432(χ q:Site m×Fin 3→ℝ):
    ∀ᶠ s in 𝓝 (0:ℝ),∀y,actualFrameExpGroup (fun c=>rawTopNativeCoarseGaugeFrameLog432 χ q s (y,c))=
      rawTopNativeCoarseGaugeFrame432 χ q s y:=by
  apply eventually_all.2
  intro y
  let u:=fun s=>rawTopNativeCoarseGaugeFrame432 χ q s y
  have h0:u 0=1:=rawTopNativeCoarseGaugeFrameZero432 χ q y
  have hQ:=rawTopNativeCoarseGaugeFrameEntrySmooth432 χ q y
  have hre:ContinuousAt (fun s=>(fundamental (u s) 0 0).re) 0:=Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
  have hc:ContinuousAt (fun s=>chord (u s)) 0:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hc0:chord (u 0)=0:=by rw [h0,chord,traceReal_eq,fund_one];norm_num
  have hs:∀ᶠ s in 𝓝 (0:ℝ),chord (u s)<2:=hc.eventually_lt continuousAt_const (by norm_num [hc0])
  exact hs.mono fun s hs=>actualOldCompactLogExp432 (u s) hs
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseGaugeFrameLogSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseGaugeFrameLogDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseGaugeFrameLogExact432
