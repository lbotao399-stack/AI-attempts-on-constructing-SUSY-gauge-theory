import XuGap.ActualStationaryRealTaylor948

/-! Only the true real stationary branch near the flat background
is needed. Exact antiunitary relation on the open real interval
suffices; no real outside-branch or complex link selector required. -/
noncomputable section
namespace XuGap.ActualStationaryLocalTaylor948
open scoped Matrix Topology
open Filter Matrix Set
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryRealTaylor948
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {I:Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

omit [DecidableEq I] in
theorem local_real_derivative (J:M) (f:ℝ→M) (x:ℝ) (D:M)
    (l u:ℝ) (hx:x∈Ioo l u) (h:HasDerivAt f D x)
    (hf:∀ t∈Ioo l u,jReal J (f t)) : jReal J D := by
  have h0: Tendsto (fun t:ℝ=>x+t) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    have c : Continuous (fun t:ℝ=>x+t) := by fun_prop
    have cc:=c.continuousAt (x:=0)
    have hcc : Tendsto (fun t:ℝ=>x+t) (𝓝 (0:ℝ)) (𝓝 x) := by
      change Tendsto (fun t:ℝ=>x+t) (𝓝 (0:ℝ)) (𝓝 (x+0)) at cc
      simpa only [add_zero] using cc
    exact hcc.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ),x+t∈Ioo l u :=
    h0.eventually (Ioo_mem_nhds hx.1 hx.2)
  exact derivative_real J f x D h (hf x hx) (he.mono (fun t ht=>hf _ ht))

omit [DecidableEq I] in
theorem actual_local_taylor_real (J:M) (f g:ℝ→M) (x l u:ℝ) (d:M)
    (hx:x∈Ioo l u) (hf:∀ t∈Ioo l u,jReal J (f t))
    (hg:∀ t∈Ioo l u,HasDerivAt f (g t) t) (hh:HasDerivAt g d x) :
    realJet J (⟨f x,g x,((1/2:ℝ):ℂ) • d⟩:Jet (R:=M)) := by
  have gr (t:ℝ) (ht:t∈Ioo l u) : jReal J (g t) :=
    local_real_derivative J f t (g t) l u ht (hg t ht) hf
  have dr:=local_real_derivative J g x d l u hx hh gr
  exact ⟨hf x hx,gr x hx,jReal_real_smul J d (1/2) dr⟩

end XuGap.ActualStationaryLocalTaylor948
end

#print axioms XuGap.ActualStationaryLocalTaylor948.local_real_derivative
#print axioms XuGap.ActualStationaryLocalTaylor948.actual_local_taylor_real
