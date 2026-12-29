# Ordinary Gaussian radial current-spectator form factor: exact common UV cancellation and soft endpoint residue

This is a new independent ordinary continuum form-factor check of the combined *held local current-spectator* gauge/spin response, not a completed physical qP. It probes why the local polynomial gradient Ward alone does not evaluate every outer/radial contribution. Keep the same stripped P/color/Clifford normalization as the previous lattice fixtures, and a single common continuum Schwinger convention, rather than fitting the missing term to a formal Q1P value.

## 1. Actual ordinary combined symbols, radial profile and Taylor operation

Use exactly the prior literal P monitor, four allocations (d,e)=(1,2),(2,1),(0,2),(2,0), spectator f the third. Write \(q=u\,dir_d,\ r=k+q,\ p=k+\ell+q,\ K=k^2,\ P=(k+\ell)^2\). Let \(\tilde v_g=-i[(k\cdot n)m-(k\cdot m)n]\), so \(G_0=\tilde v_g/K\). The ordinary linear-Dirac hard sequential divided spin response has numerator
\[
-\gamma\cdot p\,\gamma\cdot b_e\,\gamma\cdot r\,\gamma\cdot\tilde v_g
\]
and denominator \(p^2r^2K\); the ordinary gauge-side response (genuine background Lorenz completed vertex from previous path moments) has numerator \(i\gamma\cdot p\,\gamma\cdot M\) and denominator \(p^2 P K\), with
\[
M=-K(n(b_e\cdot m)-m(b_e\cdot n))
-i[((2k+\ell)\cdot b_e)\tilde v_g+2\ell(\tilde v_g\cdot b_e)-2b_e(\ell\cdot\tilde v_g)].
\]
Signs and the same 1/6 color coefficient are exactly those of the previously reviewed bare leading kernels. The local P connector arms have zero leading ordinary projected polynomial for this source (previous exact proof); with ordinary continuum local first derivative connection and the radial f normalized at the root they vanish in this held branch. Nonlinear current and other proper subgraphs are not part of this statement.

Use normalized ordinary Gaussian radial profile \(\hat f(\ell)/(2\pi)^4=\pi^{-2}e^{-\ell^2}\), so \(f(0)=1\). This is an explicitly declared smooth auxiliary ordinary profile, not the original selected compact Ward profile. The local soft X polynomial is normalized \((dir_e\cdot x)^e/e!\). Its Fourier factor is \(i^e\partial_{dir_e}^e\hat f/e!=(-2i)^e (dir_e\cdot\ell)^e\hat f/e!\), since dir_e is null. The hard exterior jet uses coefficient of u^d times \((-i)^d\); this is the same normalization as the previous actual Taylor jets. No additional factorial appears. The root clover derivative factors \(c_N=-ik\cdot n,c_M=-ik\cdot m\) and responding \(s_N=ip\cdot n\) multiply the spin entries exactly as before. Keep denominator q Taylor at q=0 by algebraic geometric expansion; whether that operation is allowed at the overlapping soft poles is precisely what the endpoint residue tests.

## 2. Exact common Schwinger-Gaussian integration

After extracting the u^d coefficient all terms have denominators \(K^a P^b\) for positive integers a,b. Write Schwinger parameters \(t_1,t_2\), total \(\lambda=t_1+t_2\), \(\theta=t_2/\lambda\); shift internal k to \(z=k+\theta\ell\). The exponent becomes \(\lambda z^2+(1+\lambda\theta(1-\theta))\ell^2\). For each exact monomial \(k^I\ell^J\) expand \((z-\theta\ell)^I\). Products of even Gaussian coordinate moments are \((m-1)!!/2^{m/2}\), with odd terms zero. The normalization \(\int d^4k/(2\pi)^4\int d^4\ell/\pi^2\) gives the common \(1/(16\pi^2)\) factor. The remaining powers are \(\lambda^\alpha [1+\lambda\theta(1-\theta)]^{-\alpha-e-3}\), because total monomial degree including background radial factor is \(2(a+b)+2e-4\). The finite exact checker records every polynomial coefficient of these powers. Thus for \(\alpha=-1\) the common ultraviolet log coefficient per e is the integral of its coefficient over θ. Exactly:
\[
(e=0,1,2):\quad 1/9,\quad0,\quad-1/9 .
\]
Their sum is zero, consistent with the earlier exact pointwise cancellation of H_G and H_seq at zero-AP marginal homogeneous degree. The individual allocations were not allowed to choose separate UV constants.

For \(\alpha\ge0\) integrate λ:
\[
\int_0^\infty {\lambda^\alpha\,d\lambda\over(1+A\lambda)^{\alpha+e+3}}
=A^{-\alpha-1}{\alpha!(e+1)!\over(\alpha+e+2)!},\quad A=\theta(1-\theta).
\]
The exact sum of all these rational θ integrands is
\[
{700\theta^5-1652\theta^4+1426\theta^3-567\theta^2+86\theta+20\over216(\theta-1)}.
\]
There is no singularity at θ=0. The residue in the measure \(d\theta/(1-\theta)\) at θ=1 is \(-13/216\). Thus despite the common UV cancellation, naive external Taylor extraction before the soft internal integration has a nonzero *soft endpoint* logarithm. This endpoint corresponds to the overlapping response spin pole and (other arm) gauge pole at k+ℓ≈0, not the hard UV loop. It is not a physical divergence of a completed qP: it identifies a required proper outer/low-mode source subtraction or distributional continuation. The finite lattice AP-shifted jet earlier retained a specific soft correction; the present ordinary q=0 Taylor operation does not replace that correction.

## 3. Explicit auxiliary finite part, no fitted cancellation

For reference only choose the common UV cutoff \(\lambda\ge\epsilon\) on every \(\alpha=-1\) term, then send \(\epsilon\to0\) with the same radial and θ conventions. The elementary finite contribution is
\[
-\log[\theta(1-\theta)]-H_{e+1}.
\]
The exact checker gives e=0,1,2 finite integrals \(5/54,1/135,4/135\), total \(7/54\). Impose the separate soft parameter cutoff \(\theta\le1-\eta\) on the integrable positive-alpha expression before its endpoint limit. Subtract only the explicit \((-13/216)/(1-\theta)\) term to define its algebraic finite remainder: \(13/432\). Thus this **stipulated auxiliary ledger** is, in the common stripped units,
\[
\frac1{16\pi^2}\left[-\frac{13}{216}\log(1/\eta)+\frac{23}{144}+o(1)\right]
\]
after UV cancellation. This is a computed finite part in a named parameter cutoff, not an actual covariant regulator variation or physical source renormalization. The new endpoint coefficient cannot simply be discarded to force an expected formal zero. The genuine current Maxwell outer/collar source and local gradient lower-response Ward must be combined on the same normalization, together with the true off-shell relative FE and complete proper forest; a finite η prescription alone provides neither. This check deliberately keeps the actual source deficit visible.

The derivation is exact rational angular/Schwinger algebra for the stated ordinary held source shapes, not numerical fitting. Common raw current/gauge/coupling/LLC factors from the physical source remain stripped; no new physical qP number, Q2 matching or score.
