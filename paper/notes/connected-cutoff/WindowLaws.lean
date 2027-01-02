import WindowLimit

/-! # A common cutoff subsequence for the smooth and sharp bilinear sectors -/
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace Paper.Occupied
open MeasureTheory Reflection ConnectedCutoff Filter
open scoped Topology SchwartzMap
noncomputable section
variable {ι : Type} [Countable ι]
variable (N : ι → ℕ → ℕ+) (a β b t : ι → ℕ → ℝ)
    (clip : ι → ℕ → YM.RG.Clip) {c : SU2 → ℝ} (hc : IsCutoff c)
    (Z W : ι → ℕ → Matrix Field Field ℂ)
    (D E : ι → ℕ → ℝ)

theorem chiral_window_subsequence
    (hs : ∀ p, ∀ᶠ n in atTop, t p n ≤ 1/2000)
    (hZ : ∀ p, ∀ᶠ n in atTop,
      (∀ u i j d, Z p n (.bilinear u) (.strength i j d) = 0) ∧
      (∀ u v, ‖Z p n (.bilinear u) (.bilinear v)‖ ≤ D p n))
    (hW : ∀ p, ∀ᶠ n in atTop,
      (∀ u i j d, W p n (.bilinear u) (.strength i j d) = 0) ∧
      (∀ u v, ‖W p n (.bilinear u) (.bilinear v)‖ ≤ E p n))
    (hl : ∀ p j r, ∃ M : ℝ, ∀ᶠ n in atTop, |a p n|^(4*j) * (2*D p n)^j *
      chiralVariation (weightLaw (wilsonFamily (N p n) (β p n) hc)) (a p n) j r ≤ M)
    (hr : ∀ p j r, ∃ M : ℝ, ∀ᶠ n in atTop, |a p n|^(4*j) * (2*E p n)^j *
      chiralVariation (sharpLaw (N p n) (clip p n) (b p n) (t p n)) (a p n) j r ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ p j (u : Fin j → Bool) (f : 𝓢(Fin j → Space,ℂ)), TimeOrdered f →
        ∃ z w : ℂ, Tendsto (fun k => latticeCorrelation (N:=N p (φ k))
          (a p (φ k)) (β p (φ k)) c (Z p (φ k))
          (fun i => .bilinear (u i)) f) atTop (𝓝 z) ∧
        Tendsto (fun k => latticeCorrelation (N:=N p (φ k))
          (a p (φ k)) 0 (actionCutoff (t p (φ k)) (b p (φ k)) (flowAction (clip p (φ k))))
          (W p (φ k)) (fun i => .bilinear (u i)) f) atTop (𝓝 w) := by
  let B := fun q : ι × Bool => fun n : ℕ => if q.2 then β q.1 n else 0
  let C := fun q : ι × Bool => fun n : ℕ => if q.2 then c
    else actionCutoff (t q.1 n) (b q.1 n) (flowAction (clip q.1 n))
  let R := fun q : ι × Bool => if q.2 then Z q.1 else W q.1
  have hb : ∀ (q : ι × Bool) j r (u : Fin j → Bool), ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ x ∈ chiralWindow (N q.1 n) (a q.1 n) j r,
        ‖chiralSample (N q.1 n) (a q.1 n) (B q n) (C q n) (R q n) u x‖ ≤ M := by
    rintro ⟨p,_|_⟩ j r u
    · obtain ⟨M,hm⟩ := hr p j r
      refine ⟨M,?_⟩
      filter_upwards [hm,hs p,hW p] with n hn ht hw
      exact (chiralWindow_bound (a p n) 0 _ (W p n) u r _
        (sharpLaw_regular (N p n) (clip p n) (b p n) (t p n) ht)
        (sharpLaw_expectation _ _ _ ht) hw.1 hw.2).trans hn
    · obtain ⟨M,hm⟩ := hl p j r
      refine ⟨M,?_⟩
      filter_upwards [hm,hZ p] with n hn hz
      exact (chiralWindow_bound (a p n) (β p n) c (Z p n) u r _
        (weightLaw_regular (wilsonFamily (N p n) (β p n) hc))
        (weightLaw_expectation _ hc) hz.1 hz.2).trans hn
  obtain ⟨φ,hφ,hm⟩ := window_subsequence (fun q : ι × Bool => N q.1) (fun q => a q.1) B C R hb
  refine ⟨φ,hφ,fun p j u f hf => ?_⟩
  obtain ⟨z,hz⟩ := hm (p,true) j u f hf
  obtain ⟨w,hw⟩ := hm (p,false) j u f hf
  exact ⟨z,w,hz,hw⟩

end
end Paper.Occupied
