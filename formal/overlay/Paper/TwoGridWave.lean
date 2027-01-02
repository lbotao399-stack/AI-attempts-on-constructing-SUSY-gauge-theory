import Paper.Identities
import Paper.Vary

/-! # A transverse wave on both physical grids

The positive link direction is 1. Axis 0 is transverse. Each actual
two-link product doubles the amplitude and shifts the phase. The
normalized second difference agrees before taking any limit. -/

namespace Paper.Wave
open Filter
open scoped Topology
noncomputable section
variable {N : ℕ+}

/-- Vary the third color of links in direction 1. An arbitrary phase
allows both real waves and their translates. -/
def wave (N : ℕ+) (a : Fin 4) (q θ t : ℝ) : GaugeField N :=
  fun e => if e.2=1 then arc 2 (t*Real.cos (q*(e.1 a).val+θ)) else 1

lemma zero (N : ℕ+) (a : Fin 4) (q θ : ℝ) : wave N a q θ 0=trivialField N := by
  funext e
  simp [wave,trivialField,arc_zero]

theorem transverse (N : ℕ+) (q θ t : ℝ) :
    fermionLinks (wave (N*2) 0 q θ t)=wave N 0 (2*q) (q+θ) (2*t) := by
  funext ⟨x,i⟩
  by_cases h : i=1
  · subst i
    have e : (fineSite x 0).val=2*(x 0).val+1 := by
      unfold fineSite
      apply ZMod.val_natCast_of_lt
      have b := (x 0).val_lt
      change 2*(x 0).val+1 < N.val*2
      omega
    have z : (fineSite x+unitStep 1 : Lattice (N*2)) 0=fineSite x 0 := by
      rw [Pi.add_apply,step_other (by decide : (1:Fin 4) ≠ 0),add_zero]
    simp only [fermionLinks,wave,if_true,z,e,← arc_add]
    congr 1
    push_cast
    ring_nf
  simp [fermionLinks,wave,h]

def response (S : GaugeField N → ℝ) (q θ t : ℝ) : ℝ :=
  (S (wave N 0 q θ t)+S (wave N 0 q θ (-t))-2*S (trivialField N)) /
    (N.val^4*q^2*t^2 : ℝ)

theorem normalized (S : GaugeField N → ℝ) (q θ t : ℝ) :
    response (fun U : GaugeField (N*2) => S (fermionLinks U)) q θ t =
    response S (2*q) (q+θ) (2*t) := by
  rw [response,response,transverse,transverse,links_trivial,mul_neg]
  congr 1
  change (((N.val*2 : ℕ) : ℝ)^4*q^2*t^2) = _
  push_cast
  ring

theorem limit (S : GaugeField N → ℝ) (q θ j : ℝ)
    (h : Tendsto (response S (2*q) (q+θ)) (𝓝[≠] 0) (𝓝 j)) :
    Tendsto (response (fun U : GaugeField (N*2) => S (fermionLinks U)) q θ)
      (𝓝[≠] 0) (𝓝 j) := by
  have b : Tendsto (fun t : ℝ => 2*t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have e : Continuous fun t : ℝ => 2*t := by fun_prop
      simpa using (e.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show t≠0 from ht)
  exact (h.comp b).congr' (Eventually.of_forall fun t => (normalized S q θ t).symm)

end
end Paper.Wave
