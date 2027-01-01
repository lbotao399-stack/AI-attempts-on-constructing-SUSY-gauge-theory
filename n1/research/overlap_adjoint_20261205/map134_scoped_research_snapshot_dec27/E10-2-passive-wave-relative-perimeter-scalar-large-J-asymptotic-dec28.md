# Candidate perimeter scalar integral: rigorous large-J mathematical asymptotic
Dec28, 944scope. This is an analytical theorem about the EXPLICIT scalar integral of E10-2-passive-startup-wave-path-relative-perimeter-limit-candidate-dec27.md §4, NOT an independent verification that scalarization equals entire actual wave, nor a simultaneous changing-J/L error bound. Fixed-J exploratory numerical values (J=6 negative) do NOT extrapolate; this asymptotic gives a different positive sign for large J, conditional on that scalarization. No grade.

Let J→∞, m=J−1, c_J=2J+6 uniform patch family admitted by November §7.1 (rounding irrelevant in fixed-J L→∞). Define
 b(t)=(sin(t/2)/(t/2))^m, a(t)=sin((J+3)t)/((J+3)t),
 B(q)=∏ b(q_i), v(q)=Σ_l B(q+2πl)^2 ·2(q+2πl)/|q+2πl|²,
 t=q_μ+2π n, d(t)=b(t)−a(t),
 v_t(q)= b(t) Σ_{l:l_μ=n} [∏_{ν≠μ}b(qν+2πlν)^2] ·2(q+2π l)/|q+2πl|².
At q=0 use limiting algebraic integrands; measure zero. Earlier scalarization (with relabel n=−r) defines
 b_ext=−d/(2t), b'_ext=−1_{μ=0}(t a′+d)/(2t²), u=(v_t−a v)/(4t),
 I_J=Σ_{μ,n}∫_{[-π,π]^4} b_ext(b'_ext v_0+u·v)/(1+|v|²) dq/(2π)^4.
All this is pure scalar math once defined, irrespective of its physical prefactor. Claim
                  lim_{J→∞} I_J = 1/(32π) > 0.

## 1. Uniform alias estimates
For any nonprincipal alias l≠0, at least one |q_i+2πl_i|≥π. Then |sinc((q_i+2πl_i)/2)|≤2/π<1 and also ≤C/(1+|l_i|). For fixed derivative order in q, every b and b² derivative is bounded by a fixed polynomial J times same power with finitely reduced exponent; all nonprincipal alias sums (including first derivatives of v and fixed additional factors 1/|q_l|) are uniformly O(e^-cJ). This follows by reserving a fixed exponent≥4 in each coordinate for absolute summation, and using strict 2/π in at least one coordinate for remaining exponent. Thus
 v=v^0+O(e^-cJ), v^0=2B(q)^2 q/|q|²,
with derivative difference O(e^-cJ), uniformly q on cube. For principal v_t (n=0), v_t=v_t^0+O(e^-cJ), v_t^0=2 B(q)^2 q/(b(t)|q|²) (b(t)>0 on principal cube); nonprincipal longitudinal n≠0 all v_t exponentially suppressed with summable polynomial n tails. This latter assertion uses ONE power b(t) rather than squared, still exponential strict. Do not divide by b(t) in error terms: bound v_t from its explicit sum.

Parity makes v_0/(1+v²) odd in t=q_0 and even in other axes, and same for v^0. The alias difference of these functions divided by t is uniformly O(e^-c′J). To justify near t=0, compare first t derivatives and integrate from 0. The function F(v)=v_0/(1+|v|²) has bounded first derivative and Hessian ≤C/(1+|v|)^3. For |q|≤J^-1/2, B² bounded below fixed c, so |v^0|≳1/|q| and |∂v^0|≤C(|q|^-2+J), whose product with Hessian bound is uniformly polynomial in J (indeed bounded there). For |q|≥J^-1/2, |∂v^0|≤C J^C; hence derivative difference O(e^-c′J) everywhere. At q=0 use limit. Thus the singular-looking factor v_0/t causes no alias-tail problem. Nonprincipal n derivative term |d(t)(ta′+d)/t³|≤C/(J|t|^4) since a=O(1/(J|t|)), ta′ bounded and b exponentially small with summable n tail. The full nonprincipal derivative contribution O(1/J). Nonprincipal n single term: v_t exponentially small, while |d a/t²|≤C/(J² t^4), hence O(J^-2). All alias replacements in principal integrals have only polynomial J loss: near t=0, |d|≤C J² t², ta′+d also O(J²t²); away finite denominator. Therefore negligible.

## 2. The four single terms vanish
By symmetry one principal single integrand suffices:
  − d(t)/(8t²) · (v_t·v−a(t)|v|²)/(1+|v|²).
For |t|≤J^-1/2, b(t) bounded below and |v_t|≤C|v| up to exponential aliases, so ratio≤C max(0,|v|²/(1+|v|²)). On region |q|≤C√(log J/J) this is ≤C; outside use b(q_i)^2≤exp(−c J q_i²) on cube (sinc log has strict negative quadratic bound). Choose fixed C large so outside integral O(J^-K) for arbitrary fixed K; |v|²≤C e^-cJ|q|²/|q|². Thus for each such t, integral over q_perp is O((log J/J)^{3/2}). Also
  ∫_{|t|≤J^-1/2} |d(t)|/t² dt ≤C J
from |d|≤C min(J²t²,1). Product O(J^-1/2(log J)^{3/2})→0.
For |t|≥J^-1/2, use |v_t·v|/(1+|v|²)≤|v_t|/2 and |v|²/(1+|v|²)≤|v|/2, and principal |v_t|+|v|≤C√J B_perp² (since |q|≥|t|≥J^-1/2 and b(t)≤1). Integral q_perp ≤C J^-1 because ∫ B_perp²≤C J^-3/2 by Gaussian sinc bound. Here |d|≤2 and ∫t^-2≤C√J, product O(J^-1/2)→0. Exponential alias errors already removed. All four single contributions vanish.

## 3. Uniform transverse shell response
Define principal derivative response
 Z_J(t)=∫_{[-π,π]^3} 2 B(t,q_perp)^2 / (r²+4 B(t,q_perp)^4) d³q_perp,
 r²=t²+|q_perp|².
By §1 this equals ∫ v_0(t,q_perp)/(t(1+|v|²)) up to uniform exponential error. We prove sup_t J Z_J(t)≤C and, for every fixed s,
        J Z_J(s/(J+3))→12π².

Restrict to r²≤C log J/J. Outside, integrand≤2e^-cJ r²/r², integrate uniformly t to negligible O(J^-2) for sufficiently large fixed C (use r≥√(C logJ/J), or estimate ∫ over all q_perp outside with denominator radius at least threshold). Inside, exact sinc expansion gives
 B(q)^2 = exp(− J r²/12) [1+o(1)]
uniformly, since m=J−1 and J r⁴=O((logJ)^2/J). Function 2x/(r²+4x²) changes by at most relative 1+O(ε) if x multiplied by 1+O(ε) (positive numerator/denominator). Thus comparison to Gaussian radial response uniform in t. Extend that radial Gaussian integral over all R³ (outside same ball negligible).

Let u=J r²/12, u_t=J t²/12. Then Gaussian integral is
 π (12/J)^{3/2} ∫_{u≥u_t} √(u−u_t) e^u/[1+(3u/J)e^{2u}] du.
It is bounded by the t=0 integral (remove u_t and use √u). Let u0>0 solve (3u0/J)e^{2u0}=1, so u0→∞ and e^{u0}=√(J/(3u0)). Shift v=u−u0. After multiplying by J, prefactor and numerator yield
 24π ∫_{v≥u_t−u0} √((u0+v−u_t)/u0) · e^v/[1+(1+v/u0)e^{2v}] dv.
For v≥0, bound √(1+v/u0)e^v/(1+(1+v/u0)e^{2v}) ≤ e^-v. For −u0≤v≤0, numerator sqrt≤1 and denominator≥1, so ≤e^v. Hence uniform integrable domination independent of t,J, and for t=s/(J+3), u_t→0. Pointwise limit e^v/(1+e^{2v}); ∫ℝ equals π/2 by z=e^v. Thus JZ→24π·π/2=12π² and uniform bound as claimed. Actual smoothing on all four axes included; dominant shell q_perp²≈6 log J/J, far from coarse nonprincipal momenta.

## 4. Remaining derivative integral and exact constant
After negligible alias errors from §1, only μ=0,n=0 derivative part remains:
 I_der = 1/[4(2π)^4] ∫_{-π}^{π} [d(t)(t a′(t)+d(t))/t²] Z_J(t) dt.
Set s=(J+3)t, then d(t)→d∞(s)=1−sinc s for each fixed s, t a′=s(sinc s)′. Uniformly |d(t)|≤C min(s²,1), |ta′+d|≤C min(s²,1) (sinc derivative identity s a'=cos s−sinc s; b near zero Taylor with m/(J+3)² bounded). Thus scalar divided by s² bounded C min(s²,s^-2). By §3, JZ bounded and tends 12π², so dominated convergence gives
 lim I_der = (12π²)/(4(2π)^4) ∫ℝ d∞(s)[s (sinc s)' +d∞(s)]/s² ds.
Since d∞'=−(sinc)', integrate derivative of d∞²/s: both endpoints vanish (d∞=O(s²) at 0 and bounded at infinity). Therefore integral =½∫ d∞²/s² ds.
Use sinc(s)=∫_0^1 cos(ts)dt. Elementary identity ∫ℝ(1−cos(ts))(1−cos(us))/s² ds=π min(t,u) for t,u≥0, following from ∫(1−cos as)/s² ds=π|a| (integrate by parts and regulated Dirichlet integral). Nonnegative product permits Fubini. Integrating min over unit square gives 1/3, so ∫ d∞²/s²=π/3 and half=π/6. Thus
   lim I_der = [12π²/(4·16π⁴)]·π/6 = 1/(32π).
Single terms vanish by §2. QED scalar integral asymptotic.

## 5. Physical scope and unclosed bindings
This solves a well-defined mathematical scalar integral's J→∞ asymptotic and proves its sign eventually positive. It does NOT independently audit the source-to-scalarization sign/prefactor, nor prove the fixed-J L-limit uniform in J along the actual delayed Common schedule. The actual ratio is chosen after J-dependent constants; no quantitative convergence-in-L bound with explicit J dependence was established, so simultaneous J,L limit cannot be asserted. Remaining actual rooted/paired scalarization may alter the perimeter contribution, and full wave+passive/inherited drift need all source terms. Fixed-J numerical −.01628 for J=6 is only exploratory and is consistent with possible sign change. Do not infer physical divergence or fixed original criterion closure absent exact actual wave coefficient comparison. Signed 944scope.
Independent /root/945_scope_review signed narrow ACCEPT large-J pure scalar theorem §§1–4, 00:05 UTC Dec28: Gaussian radial prefactor π(12/J)^1.5 and u0 shift give 24π, dominated e^-|v| and JZ→12π²; singles O(J^-1/2 log^1.5), alias tails exponential or 1/J, derivative IBP π/6 using sinc/min integral π/3. Thus mathematical I_J→1/(32π) checked independently. Not actual L(J) simultaneous schedule, not full physical wave sign.
