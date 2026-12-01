# C14 ordinary temporal Wilson energy: exact original spin measure and trace cutoff

Use original physical transfer T=M^(1/2) K M^(1/2) on the Gauss-invariant space, original β=4/g² and m=−t with 0≤t≤1/2592. Here M=vF_m is the positive spatial/Fock multiplier from [original coherent transfer (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L10-L94). We consider one literal temporal plaquette, hence one spatial edge's convolution factor in one kinetic interval; restore the original Gauss projector to the plaquette observable. This is the **undamped** local deficit 1−τ, not the bounded relative finite mark exp(−sτ).

Let P_j be its one-edge electric representation projector, which commutes with Gauss projection and K. Freeze T and put W=M^(1/2)T^(N−1)M^(1/2)≥0. The original signed partition Z=Tr(WK) is strictly positive. The exact data needed for this trace are the positive probability weights

    μ_j = Tr(W K P_j)/Z,    Σ_j μ_j=1.

Their positivity follows by trace of products of positive operators, and does not imply pointwise positive compact Pfaffian. By the exact physical one-link kinetic eigenvalue λ_j(β)=2 I_(2j+1)(β)/β, the normalized original plaquette deficit is

    E_signed[1−τ_p] = 1 − Σ_j μ_j [λ'_j(β)/λ_j(β)].             (1)

This gives the cutoff-independent **one-sided** upper bound 1 for every t in the original negative cap. Lower control requires paying the high-spin tail; there is no finite relative-form operator bound for the deficit. From the exact positive Bessel series, the derivative ratio satisfies

    2j/β ≤ λ'_j(β)/λ_j(β) ≤ 2j/β + β/[2(2j+2)].

For the upper bound view k as the series-internal nonnegative count with weights w_k∝(β/2)^(2j+2k)/[k! (2j+1+k)!]; then k w_k/w_(k−1)=β²/[4(2j+1+k)] gives E[k]≤β²/[4(2j+2)].

## Original one-link tilt and an exact sufficient cutoff

At the same t, let R_t(s)=Z_p(t;s)/Z(t), where the unmarked exp(−β) is held fixed and the one original p is marked by exp(+s τ_p), s>0. At the kinetic level this replaces only λ_j(β) by λ_j(β+s); it is an actual positive transfer insertion, not a phase-quenched tilt. Therefore

    R_t(s) = Σ_j μ_j λ_j(β+s)/λ_j(β)
           ≥ E_μ[exp(γ_s J)],    J=2j,  γ_s=log(1+s/β),

by termwise comparison of positive series. It follows E[J]≤log R_t(s)/γ_s, and thus

    1 − β/4 − log R_t(s)/(β γ_s) ≤ E_signed[1−τ_p] ≤ 1 .

For cut J>M, the derivative-ratio tail is at most

    R_t(s) exp(−γ_s M) [ (M+1/(e γ_s))/β + β/4 ].

Indeed each J exp(−γ_s J) beyond M is bounded by exp(−γ_s M)(M+1/(eγ_s)); the term β/4 uses the previous ratio bound. A uniform upper on R_t(s) at one fixed s/β and a suitable controlled β would supply the required trace-level domination. For growing β one can e.g. additionally replace the crude β/4 by a uniform bound on λ'_j/λ_j−2j/β: writing λ_j as x^(2j) times the integral of exp(x z)(1−z²)^(2j+1/2) over z∈[−1,1] (expand, integrate beta moments; positive normalization independent of x), the residual logarithmic derivative is the mean of z, hence lies in [0,1]. Thus the simple tightened lower bound is −log R_t(s)/(β γ_s). The upper residual 1 can likewise replace β/4 in the cutoff bracket.

## What is proved on the actual negative mass band, and what input is missing

At t=0 the original physical Pfaffian is pointwise nonnegative by the positive-mass accretive orientation and continuity, so the actual bounded pointwise tilt gives R_0(s)≤e^s. For t>0 the original canonical mass comparison still proves Z(t)≥(1−t)^(6V) Z(0), but there is no corresponding marked monotonicity given by that proof. In the kinetic-side coordinates the positive mark is A_s=K^(−1/2) K_s K^(−1/2) and the tilt is Tr(A_s(T_t^K)^N), with T_t^K=K^(1/2) M_t K^(1/2). While T_t^K≤T_0^K, ordered eigenvalues no longer determine a trace weighted by A_s; in particular Loewner order of noncommuting powers must not be substituted. The exact result is the signed positive spin distribution, the one-sided upper, and the explicit tail in terms of the truly original R_t(s). No volume-uniform R_t(s) on t≈g² and thus no two-sided original undamped insertion estimate is claimed. Local bounded variation of the spatial/Fock multiplier alone still needs a relative trace or transition law estimate for this one-edge tilted trace under Gauss projection.


## Reusing the actual signed vacuum-ratio estimate on its overlap window

[PR #161, theorem (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/team_20261124/c14/negative_mass_spectrum/README.md) controls the **same original unfluxed, thermal \(N^4\)** signed denominator: \(Z_{\rm abs}(-t)/Z(-t)\le e^{E_N(t)}\), with
\[
 E_N(t)=\frac{48e}{1-t}\bigl[Nu+(128\pi)^{3/2}N^4u^{5/2}\bigr],\qquad
 u=t+128/N^4 .
\]
There is no extra fermion source in the one-plaquette tilt, and its gauge function is pointwise bounded by \(e^s\). Thus under exactly those matching original units and boundary conventions,
\[
 1 \le R_t(s)\le e^{s+E_N(t)}, \qquad
 \sum_{J>M} \mu_J\frac{\lambda'_j(\beta)}{\lambda_j(\beta)}
 \le e^{s+E_N(t)-\gamma_s M}
       \left[\frac{M+1/(e\gamma_s)}{\beta}
             +\min(1,\beta/4)\right].
\]
Here \(\mu_J\) abbreviates the distribution at \(j=J/2\). The lower bound 1 follows by positive series, not by claiming the original signed path measure is positive. This gives a volume-uniform cutoff at fixed original \(\beta>0\) and \(t\le A N^{-8/5}\) for fixed \(A\), with explicit dependence on \(\beta\) when it grows. Simpler direct absolute domination also gives \(|E_{\rm signed}(1-\tau_p)|\le2e^{E_N(t)}\), to be combined with the exact upper 1. At \(t=0\) Pfaffian positivity also makes the lower side nonnegative. The inherited sign-ratio cost is not paid on the expected tuned negative trajectory. No new whole-history positivity or fixed-terminal conditional norm follows.

Independent checks used the pinned original transfer, Gauss restriction, the integral recurrence bounds and the tail inequality. The new overlap with PR #161 is a consequence of its actual absolute-to-signed vacuum bound, not an assumption that its inequality holds for a different conditional law.
