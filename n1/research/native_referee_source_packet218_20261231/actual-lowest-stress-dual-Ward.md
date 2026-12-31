# Actual lowest stress normalization, t dual and native prepoint Ward
Dec31. Original Action (23)–(31), PhysicalCharges (1)–(9), Algebra (3),(5),(17)–(19), HigherAction §5(15), Older fields Cor3(14), Symmetry Lemma1. Previous actual Momentum source independently accepted by B1 and U10. This supplies explicit lowest raw normalization, finite spin contraction and improvement removal before high Generation. No postpoint law.

## 1. Actual same-family a>0 before cone
Old separated normalized conserved J=J^{u∞}, |u∞|=1 and reflected barJ are actual finite two-channel limits of the same fixed physical hard-two lower-family fit (prior actual supercurrent recurrence and double scalar normalization). At thin reference q the actual current is J=Λ_q O^[q](σ_q S+τ_q T), |σ_q|→1, τ_q→0, Λ_q≠0; reflected partner has conjugate coefficients, not independent current fit. Actual old two charged bilinear basis matrix m_q invertible from actual ordered column lifting. Action(23) yields fixed endomorphism c of their 2D space by local double shell. Action(25)–(27), actual separated four-field test and same integrated denominator, gives s_q^{-1} m_q^{-1} c m_q→c_0 I, s_q=|Λ_qσ_q|²a_q^{-1}Ŝ_q^{-2}h^{-2}>0 (matrix similarity orientation depends on row convention; invariant result). PhysicalCharges Lemma1 free same-old C sign flux gives c1=2π²κ, c2=−4π²κ', c0=−2c1c2=16π⁴κκ'>0 from actual positive free reflected normalizations.
Thus c has equal nonzero eigenvalues a and c=a(1+n), n²=0. Reflection exchanges actual B1,B2 up to unit phase and relates both normalized currents; Action(28),(29) equal modulus p_q,r_q,r'_q of entries of nilpotent n_q. Fixed outer shell around small bilinear pair, Action(30): identity terms cancel by exact continuous translation; scaled h⁴ shell bounded by actual separated RP Cauchy and thin pair four-read norm. Derivative cross pair h⁴a_qD12 tends nonzero free derivative, diagonal derivative pairs→0. Hence |p_q|≤Ca_q+o(1)|p_q|, so ||n_q||≤Ca_q. Actual ordered inverse condition number ≤C(1+C/L)^q at fixed sufficiently large L gives ||n||→0. Then a/s_q→c0>0 with a fixed nonzero complex number and s_q positive, so a>0. This is old actual Action/PhysicalCharges proof, not inference from later H≥|P|. Same scalar a passes by actual r and same-bare common selected high reentry; no new fit.

## 2. Exact t basis and finite dual
Old t^ν_(αdotα)=(γν C_old^-1)_{plus,minus}. Literal native Paper.gamma is Euclidean old gamma after axis relabel old time4→native3. C_old=−Paper.chargeConj, C_old^-1=Paper.chargeConj exactly (C_target²=−I). Thus tν=(Paper.gamma ν * Paper.chargeConj)[:2,2:], NOT Minkowski Paper.diracGamma. Explicit native-index matrices t0=[−i,0;0,i], t1=[−1,0;0,−1], t2=[0,i;i,0], t3=[0,−1;1,0]. Let T_(αdotα),ν=t^ν_(αdotα). Original Algebra(3) gives TT^T=G=−2 εplus⊗εminus, G²=4I. Hence dual L=GT/4=bar T/2 and Σα,dotα (conj(tσ)/2)tν=δσν.
Independent exact SymPy run on literal Paper.gamma and C_old: TT^T=G, G²=4I, dual.T*T=I, T†T=2I, dual=bar T/2 all PASS. No fit or lattice limit tested.
Proposed source-only Lean fragment (read-only; no compile):
```lean
import Paper.Symmetry
open Matrix Complex
open scoped BigOperators
namespace Step17Source.Prepoint
noncomputable section
def oldTMixed (ν : Fin 4) (α d : Fin 2) : ℂ :=
  (Paper.gamma ν * Paper.chargeConj) (Fin.castAdd 2 α) (Fin.natAdd 2 d)
def oldTDual (σ : Fin 4) (α d : Fin 2) : ℂ :=
  conj (oldTMixed σ α d) / 2
theorem oldTDual_pair (σ ν : Fin 4) :
    (∑ α : Fin 2, ∑ d : Fin 2,
      oldTDual σ α d * oldTMixed ν α d) =
        if σ = ν then 1 else 0 := by
  fin_cases σ <;> fin_cases ν <;>
    simp [oldTDual, oldTMixed, Paper.gamma, Paper.chargeConj,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_succ] <;> ring
end
end Step17Source.Prepoint
```
Replay against exact author objects, if simplifier needs literal Fin or conj entries enumerate 16 cases. No arbitrary inverse witness.

## 3. Actual raw Θ and lowest translation coefficient
Original actual T_(μ,αdotα)=bar q_dotα J_(μα), mirror T̃=qα barJ_(μdotα), actual centered local dimension-4 classes from physical old shell-contact proof. Algebra(17):
 T_(μ,αdotα)=a Σν tν_(αdotα)[Θ_(μν)+½ C1_(μν)+ς/4 C3_(μν)].
C1_(μν)=∂νRμ−δμν∂·R, C3_(μν)=Σρσ ε_(μνρσ)∂ρRσ, genuine lower profile derivative coordinates ∂νR(g)=−R(∂νg). Then the finite actual label constructor is
 Θ_(μσ)=a^-1 Σα,dotα dual_(σ,αdotα) T_(μ,αdotα)−½C1_(μσ)−ς/4 C3_(μσ).
Both improvement fluxes at compact separated χ vanish exactly: C1 cancellation after interchanging two smooth test derivatives, C3 antisymmetric ρμ against symmetric ∂ρ∂μχ. Keep the complete actual nested/marked pairing, no new scalar or equal-time extension. Action(24) old T double shell on charged B gives −a Σν tν ω(B(∂νg)W). Multiply dual, sum spin pairs, divide actual a ONCE: Σμ ω(Θ_(μσ)(∂μχ)B(g)W)=−ω(B(∂σg)W). Same mirror. HigherAction §5 actual old multiplet and Jacobi extensions, Older Cor3(14) gives all lower ≤4.5 using same-law r and previously accepted lower generation/marked proof; not inferred from charged scalar equation alone. Thus normalized stress actual finite fixed lower label, no arbitrary spatial/curvature coefficient. Absolute a calibration independent of e; selected e=0 relevant to later global charge. Target Θ^Mom μσ=−eμeσ • r(Θ_(μσ)) with e=[1,1,1,−1], since ∂oldμ=eμ∂targetμ. This is target plus profile derivative. Native finite dual and a≠0 pay cancellation, remaining actual T and normalized a source not declared in #2330 natively.

## 4. High finite-series actual roster and native boundary
Actual Generation Thm1/2(a), not generic high approximation. At fixed weight w≥5 choose common compact U and finite spectator words exactly Θ(∂χ)W and each differentiated spectator word from previous prepoint proof. At each retained q, actual tuned d_k(o) from finite window (Generation(25)–(27) and actual increasing null rank); solve finite independent top reading matrix basis with actual I_q/derivative-profile coordinates and macro sum a_r⁴ Σ_o L_{q,r}. Actual residual P_q^C M_{0,q}^{−1+9ε}≤C M^-4/5. This constructs finite E_q of ≤4 lower fields in U simultaneously with RP norm error ≤C M^-4/5 for all fixed named spectators. Induct over finite descending weights to produce E_n with only ≤4.5 fields, tolerance 1/(n+1), SAME E_n for all shell and differentiated spectator evaluations. Coefficients supplied by actual tuned d, columns, inverse. Translate only for elementary positive-time norm, same raw law. Vacuum norm1 yields both scalar limits. Prior source-only finite list actualHighSlotMovedWard helper consumes these limits; derivative moved BEFORE approximating, so no derivative convergence of E_n. Then sequential replacement of arbitrary high spectators with finite coefficient-aware errors. Native source registration still actual typed Q/raw fields, low stress T/a and actual selected higher coefficient maps plus Generation norm estimate. #2323/#2330 PointsFromWords closed consumer does not supply this. No native replay, no score.

Exact SymPy finite matrix check performed using literal prior frame script values, no GitHub writes.

## 5. Exact finite improvement cancellation as typed profile identities
Take actual lower derivative-profile generator e_ν from Short/Fields; by literal finite raw derivative-coordinate definition and same-reference quotient, W((e_ν v,h)::w)=W((v,der ν h)::w) on separated supports. This is profile derivative, not derivative of point field. Define Dν=−eν for old physical derivative. For actual R label and χ, C1_(μν)=Dν Rμ−δμν Σρ Dρ Rρ, C3_(μν)=Σρσ ε_(μνρσ)Dρ Rσ, exact Algebra(5). In typed shell sum at fixed ν all tests der μ χ compact away from other slots, and double derivatives have support inside der μχ (hence still disjoined). Finite linearity from Words.lawNode and literal derivative-profile identity yield
 Σμ W((C1_(μν),der μχ)::w) = −Σμ W((Rμ,der ν(der μχ))::w)+Σρ W((Rρ,der ρ(der νχ))::w)=0,
by exact commuting real-coordinate derivatives of a Schwartz test. C3 similarly is −Σμρσ ε_(μνρσ) W((Rσ,der ρ(der μχ))::w); swap dummy μ,ρ, antisymmetric ε and symmetric profile derivative imply this scalar equals its negative, zero over ℂ. No singular diagonal or operator-domain assumption, no e=0. Thus the finite dual stress constructor using actual T/(a) can even use unimproved version for Momentum since improvements add exact zero, but literal symmetric Θ desired elsewhere uses both subtractions. This is concrete source for the lowest native field read; no generic improvement-zero premise.


## 6. Replay scope
B1 and Cold2 independently accepted the finite stress algebra. The exact finite matrix calculation passed. A bounded strict Lean attempt on an equivalent finite contraction source timed out with no diagnostic. The separate exact native file ActualOldStressTDual432 (SHA aa13dfc77f425b321ebf41a721f19f3c03c097f49c301f93fc5d57d48ed79e98) remains pending a successful full replay. No score.
