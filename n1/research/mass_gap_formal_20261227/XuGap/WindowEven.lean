import XuGap.WindowOdd

/-!
# The two charge orders after imposing the moving mass window

On a nonvanishing patch use the same division as on the full
timelike space. The spectral restriction must commute with both
charges. The factor left after normalization is 1/t where t is
the fixed ratio of transfer to external energy.
-/
noncomputable section
open Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap

variable {Λ : Type*} {H : Λ → Type*}
    [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    [∀ l, CompleteSpace (H l)]
    {A : ∀ l, ℝ → Momentum → H l →L[ℂ] H l}
    {P : ∀ l, ℝ → H l →L[ℂ] H l} {Ω : ∀ l, H l} {w K s t : ℝ} {n : ℕ}
    {W : ∀ l, ℝ → ℕ → H l →L[ℂ] H l} {v : Momentum}

theorem window_even (a : ∀ l, TimelikeEven (P l) (Ω l) w v (A l))
    (u : WindowOdd W (fun l => (a l).innerBar))
    (z : WindowOdd W (fun l => (a l).innerQ))
    (comm : ∀ l b n E, 0 < E → Commute (W l b n) ((a l).Q E) ∧
      Commute (W l b n) ((a l).bar E))
    (ha : ∀ l E, 0 < E → E ≤ 1 → RegularBand (A l E))
    (χ : CompactTransfer) (hv : ∀ k ∈ tsupport χ.f, ⟪k,v⟫_ℝ ≠ 0)
    (hK : 0 < K) (hs : 0 < s) (hn : 0 < n) (ht : 0 < t) :
    MeanSmall (fun l j =>
      let E := s*trialEnergy j
      ‖W l (K*trialEnergy j) n (P l E (shellRead χ.test (t*E) (A l E) (Ω l)))‖ /
        E^(w+1)) := by
  obtain ⟨d,hd,_⟩ := patch_divide χ v hv
  have hu := u.shell hK hs hn (fun l E he h => (ha l E he h).act _ _) d (fun E => t*E)
  have hz := z.shell hK hs hn (fun l E he h => (ha l E he h).act _ _) d (fun E => t*E)
  refine MeanSmall.compare ?_ ((hu.add hz).mul (inv_pos.mpr ht).le) ?_
  · intro l j
    have := trialEnergy_pos j
    positivity
  filter_upwards [trial_small hs] with j he
  intro l
  let E := s*trialEnergy j
  obtain ⟨hq,hb⟩ := (a l).bound E he.1
  obtain ⟨h0,h0'⟩ := (a l).zero E he.1
  obtain ⟨hc,hc'⟩ := (a l).preserve E he.1
  obtain ⟨hw,hw'⟩ := comm l (K*trialEnergy j) n E he.1
  rw [inv_mul_eq_div]
  exact vacuum_even_scale he.1 ht w (vacuum_even_bound (ha l E he.1 he.2)
    ((a l).mixed E he.1) (mul_pos ht he.1) ((a l).deriv E he.1 he.2)
    hq hb h0 h0' (hw.mul_left hc) (hw'.mul_left hc') hd)

#print axioms XuGap.window_even
end XuGap
