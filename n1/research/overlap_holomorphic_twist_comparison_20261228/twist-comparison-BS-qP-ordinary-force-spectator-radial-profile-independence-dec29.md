# Radial profile independence of the ordinary common-force spectator cancellation

This upgrades the prior Gaussian common-scale value to every ordinary smooth radial normalized profile, including the original-type compact radial shell (f constant1 near P). It is still a conditional ordinary force/relative source prescription, not actual selected lattice matching.

Let \(L=\ell^2\) and take the radial Fourier weight \(W(L)\) normalized by \(\int_0^\infty L W(L)\,dL=1\), so \(f(0)=1\). With \(d^4\ell/\pi^2=L\,dL\,d\sigma/(2\pi^2)\) in the preceding normalization, the Gaussian was \(W=e^{-L}\). A smooth compact radial f has Schwartz radial Fourier weight; W may be signed. Assume the fixed finite derivatives and moments used below, true for such f. Because each null dir_e satisfies \(dir_e^2=0\), the background Fourier polynomial weight is exactly
\[
\frac{(2i)^e}{e!}(dir_e\cdot\ell)^e W^{(e)}(L).
\]
Thus the ordinary Schwinger polynomial/angular coefficients of the previous force source are unchanged; only the radial integral replaces the Gaussian derivative. For the grouped held coefficient labelled e and α put
\[
w_e(L)=\frac{(-1)^e L^{e+1}W^{(e)}(L)}{(e+1)!}.
\]
By e integrations by parts, \(\int w_e=1\). The boundary terms vanish for the stipulated smooth radial weight because the exponent at0 is at least 1 (including the log case), and all derivatives decay at infinity. Let \(m=\int L W(L)\log L\,dL\). Differentiating the elementary power integration or integrating by parts against \(L^{e+1}\log L\) gives
\[
m_e:=\int w_e(L)\log L\,dL=m+H_{e+1}-1.
\]
For the Gaussian \(m=1-\gamma\), hence \(m_e^G=H_{e+1}-\gamma\). The difference \(m_e-m_e^G\) is the SAME \(\Delta m=m-1+\gamma\) for every e. No positivity of the Fourier weight is needed.

## Exact radial factorization of the Schwinger computation

After expanding k and performing the same Gaussian k angular moment as before, the Gaussian factor \(\lambda^\alpha[1+\lambda A]^{-\beta}\), \(A=\theta(1-\theta)\), \(\beta=\alpha+e+3\), is now
\[
\frac{\Gamma(e+2)}{\Gamma(\beta)}
\int_0^\infty w_e(L)\,L^{\alpha+1}\lambda^\alpha e^{-\lambda A L}\,dL .
\]
This is immediate from the sphere vs Gaussian ℓ monomial moments (divide by Γ(β)) and \(L^{\beta-1}W^{(e)}(L)=(-1)^e(e+1)!w_e(L)L^{\alpha+1}\). The Fourier factor sign relative to the Gaussian is already included in w_e. For the common regulator \(\lambda\ge\epsilon\), \(e^{-\mu^2\lambda}\), change variable \(\lambda'=\lambda L\); the lower cutoff becomes \(\epsilon L\), damping \(\mu^2/L\). Thus the same exact polynomial coefficient integrals over θ remain, with the following two radial moment shifts.

For the α=-1 UV finite part at fixed L the logarithmic term after \(-\log\epsilon\) is \(-\log A-\log L-\gamma\). Average over w_e. Relative to the Gaussian the change is \(-\Delta m\) times the previously computed held UV log coefficient for that e. Total held UV coefficient is \(-1/9\), so UV finite change is \(+\Delta m/9\).

For α≥0 the ordinary rational θ integrals with their common endpoint subtraction are unchanged after \(\lambda'\) scaling. At the soft endpoint \(A\sim\delta=1-\theta\), the damped factor is equivalently \((A+\mu^2/L)^{-\alpha-1}\) times the same ordinary Beta normalization, and the normalized endpoint constant is
\[
\int_0^1 \frac{d\delta}{\delta}
   \left(\frac{\delta}{\delta+\mu^2/L}\right)^{\alpha+1}
=\log(1/\mu^2)+\log L-H_\alpha+o(1).
\]
This follows by direct integration or the previous beta-prime log moment. Averaging over w_e gives \(m_e-H_\alpha\), hence relative to Gaussian the change is \(+\Delta m\) times each soft residue \(r_{e\alpha}\). Their sum is the SAME \(-1/9\), so the soft finite change is \(-\Delta m/9\). They cancel exactly. The endpoint constant from \(A=\delta(1-\delta)\) instead of δ is the same finite rational θ remainder as before and is independent of L. Fixed ε,μ operations are legitimate absolutely convergent integrals; the limit comparison in L is justified by the finite weighted \(\int |w_e(L)|(1+|\log L|)\,dL\) and power moments (split L near0 and infinity, use the elementary log/scale bounds of the regulated terms). No uniform positivity assumption or interchange of separate divergent pieces is used.

The local Weyl contact residual is \(+(1/9)/\lambda\) independent of radial shape because all needed first and two-null-direction second derivatives of a radial f at the root vanish (or f=1 near root). Thus the complete ordinary grouped value remains exactly \(1/72\) in stripped common \(1/(16\pi^2)\), with or without the same explicitly optional background GF contribution. The previous ordinary responding-square depends only on \(\int f'=-1\) and the same canonical raw units. Consequently their exact opposite coefficients \(+g^2/(9216\pi^2)\), \(-g^2/(9216\pi^2)\) cancel for every such radial profile in the declared coherent force/common-scale prescription, not just artificially Gaussian f.

This removes a genuine ordinary radial-profile dependence from the numerical cancellation. The ordinary full gauge/longitudinal/centered source and relative proper extension still must be identified with this force grouping (the separate explicit H0 checker exposes the Ward defect of naive integral representation); actual selected lattice current/FE/source/field-frame comparison still required. No physical qP/Q2 claim or score.
