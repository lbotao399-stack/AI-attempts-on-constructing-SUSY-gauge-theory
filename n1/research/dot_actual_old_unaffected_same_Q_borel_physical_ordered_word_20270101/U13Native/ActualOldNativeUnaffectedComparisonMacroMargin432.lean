import ActualOldNativeMacroWeakBallFits432

/-! Actual original delayed macro radius 0.8r. Same physical weak
ball D=3 floor(R/L)+4 floor(K/L)+10 with R=floor(r/100000);
pay the entire fixed native predictor comparison radius and true
coarse noise lower-stored radius. The margins are in coarse units. -/
namespace Step17Source.Occupied.Marked

theorem actualOldNativeUnaffectedComparisonMacroMargin432(r L K b:ℕ)
    (hb:1+(2*L+2*K+4)/L≤b)(hb4:4≤b)
    (hr:100*(4*(K/L)+12+b)≤r):
    let D:=3*((r/100000)/L)+4*(K/L)+10
    ((((D+3+(2*L+2*K+4)/L:ℕ):ℝ)≤(4:ℝ)*r/5) ∧
     (((D+6:ℕ):ℝ)≤(4:ℝ)*r/5)):=by
  intro D
  have h0:=actualOldNativeMacroCombinedWeakBallFits432 r L K b hr
  have h1:5*(D+3+(2*L+2*K+4)/L)≤2*r:=by
    dsimp [D]
    omega
  have h2:5*(D+6)≤2*r:=by
    dsimp [D]
    omega
  constructor
  · have h1':5*((D+3+(2*L+2*K+4)/L:ℕ):ℝ)≤2*(r:ℝ):=by exact_mod_cast h1
    have hr':0≤(r:ℝ):=by positivity
    linarith
  · have h2':5*((D+6:ℕ):ℝ)≤2*(r:ℝ):=by exact_mod_cast h2
    have hr':0≤(r:ℝ):=by positivity
    linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedComparisonMacroMargin432
