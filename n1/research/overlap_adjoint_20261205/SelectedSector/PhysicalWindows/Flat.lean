import PhysicalWindows.Stencil

/-! Use the same lifted-patch constant in both cases, for every component of the physical active cochain. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

theorem Stencil.square (h : Stencil active B Kf Kc Kt e P Q) (hn : 1 < n)
    (u : Coordinate n → ℝ) (c : Fin 3) :
    let a := slice active u c
    (a e)^2 ≤ 2*(Q a)^2 + 2*(expense B Kf Kc Kt)^2 * curlEnergy a P := by
  cases h with
  | inside base root p q hp hq ha hb ht hl =>
    exact internal hn base root e p q hp hq ha hb ht hl u c
  | crossing site site' path path' w w' hw0 hw'0 hw hw' he he' root root' left right
      conn weight hweight0 hweight hc base p q hp hq ha hb hlen hlen' hclen htlen hl =>
    exact generatedCrossingGap site site' path path' w w' hw0 hw'0 hw hw' he he'
      root root' left right conn weight hweight0 hweight hc (slice active u c) base e p q
      hp hq (ha.zero u c) (hb.zero u c) B Kf Kc Kt hn hlen hlen' hclen htlen hl

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Stencil.square
