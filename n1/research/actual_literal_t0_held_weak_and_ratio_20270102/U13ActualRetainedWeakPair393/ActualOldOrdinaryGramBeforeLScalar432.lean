import Mathlib.Tactic
/-! Exact scalar arithmetic for the pole-safe augmented solve.
S=√L, transfer T≤C/S, principal inverse I0≤CS, nonprincipal
graph D≤CS². The true solution price is bounded by one fixed
C-dependent constant times L(F+G), no inverse pole. -/
noncomputable section
namespace Step17Source.Occupied.Marked
set_option maxHeartbeats 1000000

def actualOldOrdinaryGramSolveRConst432(C:ℝ):ℝ:=C+C^2*(1+C^2)
def actualOldOrdinaryGramSolveBConst432(C:ℝ):ℝ:=1+actualOldOrdinaryGramSolveRConst432 C
def actualOldOrdinaryGramSolveAConst432(C:ℝ):ℝ:=1+C*actualOldOrdinaryGramSolveBConst432 C
def actualOldOrdinaryGramSolveConst432(C:ℝ):ℝ:=
  let B:=actualOldOrdinaryGramSolveBConst432 C
  let A:=actualOldOrdinaryGramSolveAConst432 C
  A+C*A+C*(1+B+C^2*A)+2*B

theorem actualOldOrdinaryGramBeforeLScalar432(S C T I0 D F G:ℝ)
    (hS:1≤S)(hC:1≤C)(hT:0≤T)(hI:0≤I0)(hD:0≤D)(hF:0≤F)(hG:0≤G)
    (hTcap:T≤C/S)(hIcap:I0≤C*S)(hDcap:D≤C*S^2):
    let R:=I0+T*D*(1+T*I0)
    let B:=G+R*F
    let A:=F+T*B
    A+D*A+I0*(G+B+T*D*A)+2*B≤actualOldOrdinaryGramSolveConst432 C*S^2*(F+G):=by
  let R:=I0+T*D*(1+T*I0)
  let B:=G+R*F
  let A:=F+T*B
  let R0:=actualOldOrdinaryGramSolveRConst432 C
  let B0:=actualOldOrdinaryGramSolveBConst432 C
  let A0:=actualOldOrdinaryGramSolveAConst432 C
  let Z:=F+G
  have hs:0<S:=by linarith
  have hc:0≤C:=by linarith
  have hZ:0≤Z:=by unfold Z;positivity
  have hR0:0≤R0:=by unfold R0 actualOldOrdinaryGramSolveRConst432;positivity
  have hB0:0≤B0:=by unfold B0 actualOldOrdinaryGramSolveBConst432;change 0≤1+R0;positivity
  have hA0:0≤A0:=by unfold A0 actualOldOrdinaryGramSolveAConst432;change 0≤1+C*B0;positivity
  have hR:0≤R:=by unfold R;positivity
  have hB:0≤B:=by unfold B;positivity
  have hA:0≤A:=by unfold A;positivity
  have hTD:T*D≤C^2*S:=by
    calc
      _≤(C/S)*(C*S^2):=mul_le_mul hTcap hDcap hD (by positivity)
      _=_:=by field_simp [hs.ne'] <;> ring
  have hTI:T*I0≤C^2:=by
    calc
      _≤(C/S)*(C*S):=mul_le_mul hTcap hIcap hI (by positivity)
      _=_:=by field_simp [hs.ne'] <;> ring
  have hRcap:R≤R0*S:=by
    unfold R R0 actualOldOrdinaryGramSolveRConst432
    calc
      _≤C*S+(C^2*S)*(1+C^2):=add_le_add hIcap
        (mul_le_mul hTD (add_le_add (le_refl _) hTI) (by positivity) (by positivity))
      _=_:=by ring
  have hFZ:F≤Z:=by unfold Z;linarith
  have hGZ:G≤Z:=by unfold Z;linarith
  have hZS:Z≤S*Z:=le_mul_of_one_le_left hZ hS
  have hBZ:B≤B0*S*Z:=by
    unfold B B0 actualOldOrdinaryGramSolveBConst432
    calc
      _≤S*Z+(R0*S)*Z:=add_le_add (hGZ.trans hZS) (mul_le_mul hRcap hFZ hF (by positivity))
      _=_:=by unfold R0;ring
  have hAZ:A≤A0*Z:=by
    unfold A A0 actualOldOrdinaryGramSolveAConst432
    calc
      _≤Z+(C/S)*(B0*S*Z):=add_le_add hFZ (mul_le_mul hTcap hBZ hB (by positivity))
      _=_:=by unfold B0;field_simp [hs.ne'] <;> ring
  have hSl:S≤S^2:=by nlinarith
  have h1L:1≤S^2:=by nlinarith
  have hAl:A≤A0*S^2*Z:=hAZ.trans (by
    calc
      _≤A0*(S^2*Z):=mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hZ h1L) hA0
      _=_:=by ring)
  have hDAl:D*A≤C*A0*S^2*Z:=by
    calc
      _≤(C*S^2)*(A0*Z):=mul_le_mul hDcap hAZ hA (by positivity)
      _=_:=by ring
  have hTDAl:T*D*A≤C^2*A0*S*Z:=by
    calc
      _≤(C^2*S)*(A0*Z):=mul_le_mul hTD hAZ hA (by positivity)
      _=_:=by ring
  have hGBDA:G+B+T*D*A≤(1+B0+C^2*A0)*S*Z:=by
    calc
      _≤S*Z+B0*S*Z+C^2*A0*S*Z:=add_le_add (add_le_add (hGZ.trans hZS) hBZ) hTDAl
      _=_:=by ring
  have hIAl:I0*(G+B+T*D*A)≤C*(1+B0+C^2*A0)*S^2*Z:=by
    calc
      _≤(C*S)*((1+B0+C^2*A0)*S*Z):=mul_le_mul hIcap hGBDA (by positivity) (by positivity)
      _=_:=by ring
  have hBl:2*B≤2*B0*S^2*Z:=by
    calc
      _≤2*(B0*S*Z):=mul_le_mul_of_nonneg_left hBZ (by norm_num)
      _=2*B0*S*Z:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSl (by positivity)) hZ
  change A+D*A+I0*(G+B+T*D*A)+2*B≤_
  calc
    _≤A0*S^2*Z+C*A0*S^2*Z+C*(1+B0+C^2*A0)*S^2*Z+2*B0*S^2*Z:=
      add_le_add (add_le_add (add_le_add hAl hDAl) hIAl) hBl
    _=_:=by unfold actualOldOrdinaryGramSolveConst432 A0 B0 Z;ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramBeforeLScalar432
