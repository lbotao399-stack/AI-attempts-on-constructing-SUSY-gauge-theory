# Two intervals in the selected energy input

[The flux derivation](../40/PROOF.md#4-the-absolute-plateau-and-the-selected-vacuum) cites the mathematical result Vacuum (23)–(25). That citation is sufficient for its conditional conclusion. The theorem named selectedPlateau in the reviewed packet assumes the convergence of the selected energy. A direct identification of the upstream **single-measure** Lean theorem with all the literal hypotheses of Vacuum needs an extra argument. This concerns the use of the theorem. Its abstract implication is sound.

## Which measure goes where

Let $I=[0,T]$, $I'=[c,T]$, $T=R_x/8,\ c=C_1$, and $\rho=L^{-4K}=3^{-4k'}$. For the actual shifts $\ell$ of the fixed depth sequence define
$$
 v_i^{[\ell]}=-\mathcal V_i^{-1}\log r_i^{[\ell]},\qquad
 u_{i,\ell}=\sup_{I'}v_i^{[\ell]},\quad U_i=\sup_\ell u_{i,\ell},\qquad
 E_i=\sup_\ell\int_I(e_i^{[\ell]})^- .
$$
Here $x^-=\max(-x,0)$. Vacuum (15)–(18) uses a shifted argument $\delta'\in[\delta-c,\delta-1]$ when $\delta\in I'$. The segment from $\delta'$ to $\delta$ need not lie in $I'$. With $\varkappa$ bounded above by $b$, the actual estimates are
$$
 u_{i+k',\ell}\le \rho\big(u_{i,\ell+1}+4bE_i\big),\qquad
 \left|\int_{I'}4\varkappa_i^{[\ell]} e_i^{[\ell]}\right|
 = |v_i^{[\ell]}(T)-v_i^{[\ell]}(c)|\le u_{i,\ell}.
$$
The latter bound uses nonnegativity on $I'$. See Vacuum lines 441–505 and 637–656. The distinction is also visible in the separate formal statements. In ActualRatioRecursion lines 4–15 set $(A,B,y,x)=(0,T,\delta',\delta)$. Its hypothesis $A\le y$ need not hold for $A=c$. In LogPrimitive lines 4–10 the endpoints of integration can be chosen as $c,T$ even when the containing interval is $I$.

In EnergyUniformFull lines 10–31 and EnergyActualSelection lines 11–28 the same measure occurs in **htrace** and in **originalU05EnergyNegSup851** within **hRec**. Taking Lebesgue measure on $I'$ shrinks the right side of the recurrence. Taking it on $I$ changes the endpoints in the signed trace. Neither substitution follows just by restriction. The exponential moment itself restricts without difficulty. The one-coupling conclusion at EnergyActualSelection lines 31–47 also has a weaker quantifier than the almost-everywhere selection in Vacuum, Theorem 1.

## A scalar test of the proposed substitution

This example concerns only the two estimates and their supporting scalar identities. It makes no assertion about existence of a different lattice vacuum.

Take $1\le c<T$, an integer $M$ with $P=Mc>T$, and $j=\lfloor i/k'\rfloor$. Use identical data for all shifts, $\varkappa=\pi^2/3$, and set
$$
 \phi(y)=\exp\big((y-T)\sin^2(\pi y/P)\big),\qquad
 v_i(\delta)=\rho^j\phi(\delta-(j+1)c),\qquad
 r_i=\exp(-3^{4i}v_i),\qquad e_i=v_i'/(4\varkappa).
$$
These are real analytic, $0<r_i\le1$ on $I$, and $r_i'=-4\varkappa\,3^{4i}e_i r_i$. The shift is exact,
$$
 v_{i+k'}(\delta)=\rho\,v_i(\delta-c),\qquad
 r_{i+k'}(\delta)=r_i(\delta-c).
$$
Integrating the derivative from $\delta-c$ to $\delta$ proves the displayed full-interval recurrence. The signed trace on $I'$ follows from the endpoints. On $I$, $|e_i|\le C(1+j)\rho^j$ by differentiation, so even uniform convergence to zero and the moment and low-deficit bounds with constant deficit hold.

For $j=nM-1$, the argument of $\phi$ is $\delta-nP$. On $[c,T]$ let $\eta=\min\sin^2(\pi\delta/P)>0$. Then
$$
 u_{i,\ell}+\int_{I'}e_i^-
 \le C(1+j)\rho^j e^{-nP\eta},\qquad
 v_i(0)=\rho^j,\qquad v_{i+k'}(c)=\rho^{j+1}.
$$
Thus no fixed constant multiplying the smaller negative integral gives the proposed narrower recurrence, even eventually. Also
$$
 \left|\int_I4\varkappa e_i\right|=|v_i(T)-v_i(0)|
 \ge \rho^j(1-e^{-nP\eta})>u_{i,\ell}
$$
for large $n$. This tests both direct measure substitutions with the same data. It does not contradict (23).

## A repair using the existing statements

Use [the pinned modules](SOURCES.tsv) in the namespace XuGap.NativeSchwartz. The steps below are a mathematical composition of their statements. No new Lean replay is claimed.

1. On $I$, use **originalU05NegativeTail_sup_tendsto851** on $g_i^{[\ell]}=(e_i^{[\ell]})^-$. The exponential moment, the upper bound with exponent $\theta_0/2$ and the uniform low-deficit limit are Vacuum, Lemmas 6–7. Use **originalU05EnergyNeg_finite851** there for boundedness before comparing with a real supremum. This gives $E_i\to0$.
2. Apply **originalU05EnergyUniform_finite851**, **originalU05EnergyUniform_recur851** and **originalU05EnergyUniform_tendsto851** with the preceding external $E$, stride $k'$, coefficient $4b$ and the actual shifted inequality. The base bound is Vacuum, Lemmas 2–3. The result is $U_i\to0$.
3. On $I'$ apply **originalU05Energy_abs_from_signed851** with $0<p\le\varkappa\le b$ from Vacuum (13). For every shift the inclusion of intervals gives
$$
 \int_{I'} |e_i^{[\ell]}|
 \le \frac{u_{i,\ell}}{4p}+(1+b/p)\int_{I'}(e_i^{[\ell]})^-
 \le \frac{U_i}{4p}+(1+b/p)E_i\longrightarrow0 .
$$
This proves uniform (23) without changing the original fields. For shift zero alone, **originalU05EnergyL1_source851** on $I'$ also accepts the external $U,E$ and their recurrence.
4. Still on $I'$, specialize to shift zero. Apply **originalU05Deficit_integrable851** and **originalU05ZeroEnergy_boundedDeficit851** to the measurable representatives, with finite exceptional values assigned on the zero sets. Use the latter theorem with a fixed conull predicate, even True. After it provides the deterministic period subsequence, intersect its conull conclusion with the conull set of the original construction for that very subsequence. Then select $\delta$ and its bounded-deficit refinement. This order avoids requiring a single good set for all possible period sequences. Its elementary summable version is given in [the replacement proof](../40/PROOF.md#4-the-absolute-plateau-and-the-selected-vacuum).
5. Identifying the resulting real sequences with the **same** box energies, fluxes and translation coefficients still uses Vacuum §5, Symmetry §6 and Common (1), (4). Both **originalU05Energy_density_zero851** and the reviewed **selectedPlateau** require this application outside their scalar statements.

The sign and trace modules do not remove these physical premises. PeriodicComplement assumes conservation of the complement and the A flux. CurrentFluxTrace assumes the four independent spin matrices and the current identity. RatioDerivative assumes the two derivatives with common scalar term, and RatioTraceLog assumes the limiting derivative and positivity. Their cancellations agree with Vacuum (9)–(14). RatioPositiveInduction uses a base witness, a shift, continuity, integrability and derivative information away from finitely many points. BoundedDeficitSign takes compactness with $m_0\le0,\ a_0>0$ as input even when the couplings and shifts vary. None constructs the twisted P estimates or proves compactness of the full regulated law.
