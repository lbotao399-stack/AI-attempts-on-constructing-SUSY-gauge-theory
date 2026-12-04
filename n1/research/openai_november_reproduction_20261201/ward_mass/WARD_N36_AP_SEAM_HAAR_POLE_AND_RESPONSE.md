# Actual N36 AP one-seam vacuum and ordered cofactor: Haar pole jets and finite stiffness

Use exactly the heavy \(m=-1/2,N=36\), AP seam and ordered coordinate sources of [the archived selected-pin fixture](WARD_N36_AP_SELECTED_PIN_MEASUREMENT.md): all links are flat except the forward link from \(t=35,\mathbf 0\) to \(t=0,\mathbf 0\); ordered elementary pins are \(b=(t=12,\mathbf 0,\mathrm{spin}\,0,\mathrm{color}\,0)\), \(c=(t=0,\mathbf 0,\mathrm{spin}\,1,\mathrm{color}\,0)\). Use its real charge convention \(M=CD\) and the original AP plus sign on the usual negative Wilson hop. The **actual** Wilson staple pole is \(q=1\), all six staples being identity, and the conditional gauge heatbath is \(e^{\kappa x} dq/Z_{\rm gauge}\) on \(S^3\), \(x=q_0,\ \kappa=6\beta=24\log36\). The numerator is the undivided oriented cofactor divided by the fixed flat Pfaffian reference only, not by a variable target Pfaffian. This fixture is not the complete gluino–glue Ward reader; it integrates one link with all other links frozen and establishes no unrestricted sign or score.

## Rank-one spin-sector and pole-jet calculation

Let \(D_0^{-1}(t,\mathbf 0)=A_t+B_t\gamma_0\) be the exact Fourier block in the archive, and \(d_\pm(t)=A_t\pm B_t\), both antiperiodic. Color eigenvalues on the variable seam hop are \(1,z,z^{-1}\), \(z=e^{2i\theta}\), \(x=\cos\theta\). In each charged color the perturbed temporal matrix has one endpoint update in each \(\gamma_0\) spin sector. The forward hop updates the minus sector at row 35/column 0 with coefficient \(z-1\), the reverse hop the plus sector at row 0/column 35 with coefficient \(z^{-1}-1\). The two determinant lemma factors have the same \(\alpha=d_-(-35)=d_+(35)\) by AP reflection, and each sector has spin multiplicity two. The charge pairing of the two conjugate color sectors gives one determinant, with orientation fixed at \(q=1\). Therefore
\[
 \mu=\alpha(1-\alpha),\quad y=1-x^2,\quad F=1-4\mu y,\qquad
 V(q)=\operatorname{Pf}M(q)/\operatorname{Pf}M(1)=F^2.
\]
Indeed the tensor product of the two scalar determinant factors is \(F\). The identity continues through zeros by polynomiality, although \(F\) is strictly positive in this fixture.

Set \(g=b^\top M(1)^{-1}c=-A_{12}\), \(u_-=d_-(12-35)d_-(0)\), and \(u_+=d_+(12)d_+(35)\). Rank-one Woodbury yields in the charge trace the sum
\[
 (z-1)/(1+\alpha(z-1))+(z^{-1}-1)/(1+\alpha(z^{-1}-1))
   =-4(1-2\alpha)y/F.
\]
The fixed color pin after \(S^2\) latitude average is one third the color trace by the flat exterior's global color covariance. Since the selected spin column averages the two \(\gamma_0\) sectors with equal weight, the factor in this trace is \((u_++u_-)/6\). The \(S^2\)-averaged undivided ordered cofactor is exactly
\[
 H(x)=gF^2-c_*yF,\qquad c_*=\tfrac23(u_++u_-)(1-2\alpha).
\]
For the archive's fixed rotation \(R_{00}=3/5,R_{10}=4/5\), color 0 is perpendicular to its axis; replace \(c_*\) by \(3c_*/2\) and \(y\) by \(1/5\). The verifier independently reproduces both archived outward values there.

Both pole dipoles vanish exactly (the first color variation is skew and has zero diagonal at this equal-color pin; the vacuum trace vanishes). For an independent Hessian replay use the rank-24 endpoint update \(W(q)\) in \(M\), the selected \(Q=J^\top M(1)^{-1}J\), and \(W'_a\) along the three unit quaternion circle axes, with \(R'_a=2L_a\) and \(\sum R''_a=-8I\). The oriented vacuum Laplacian is \(\frac12\operatorname{tr}[Q\sum W''_a-\sum(QW'_a)^2]\) since the linear traces vanish. The divided pin Laplacian is \(b^\top M(1)^{-1}J(-\sum W''_a+2\sum W'_aQW'_a)J^\top M(1)^{-1}c\). Color-scalar \(Q\) reduces both to 8-row spin/time operations. After restoring the product with the vacuum, the interval verifier gives
\[
 \Delta V(1)=-1.472776589203820263\ldots,\quad
 \Delta (H/V)(1)=-7.670251273537270045\ldots\,10^{-7},\quad
 \Delta H(1)=-1.535230604831739830\ldots\,10^{-6}.
\]
Each displayed value is an approximation to the verifier's included integer enclosure, not a rounded interval. The last two Laplacians are the original fixed color quantities (latitude averaging does not change a pole Laplacian). The results agree with \(-48\mu\), \(-6c_*\), and \(-48g\mu-6c_*\) obtained from the exact polynomials.

## Finite physical stiffness, without a pole asymptotic

Directed intervals certify \(g>0,\ 0<\mu<1/8,\ c_*>0\). Both \(F^2\) and \(gF^2-c_* yF\) strictly decrease in \(y\in[0,1]\), because \(F>0\) and \(d(yF)/dy=1-8\mu y>0\). Thus both are strictly increasing in \(|x|\). Conditioning on \(r=|x|\), one has \(E_\kappa[x\mid r]=r\tanh(\kappa r)\), also strictly increasing at every \(\kappa>0\). Independent-copy covariance gives a strictly positive **exact** signed stiffness response for both rows at any such \(\kappa\), not just from the leading pole jet.

At the physical \(\kappa=24\log36\) the verifier also integrates the exact one-link source polynomials and Gaussian-free Wilson heatbath with outward arithmetic. For each needed power use the absolutely convergent positive expansion of the unnormalized moment
\[
 \mathbb E_{\rm Haar}\big[x^n e^{\kappa x}\big]
 =\sum_{j\ge0}\frac{\kappa^j}{j!}\mathbb E_{\rm Haar}[x^{n+j}],
\quad
 \mathbb E_{\rm Haar}[x^{2k}]=\frac{2k-1}{2k+2}\mathbb E_{\rm Haar}[x^{2k-2}],
\]
with odd moments zero. Stop after term 400; \(\kappa<87\) so the positive residual is at most twice the exponential term 401 for all these moments. The resulting physical-unit conditional means and responses (derivative with respect to \(\kappa\)) are
\[
 E_\kappa V\simeq0.9916158333067596,\quad
 E_\kappa H\simeq5.12879015624929\,10^{-7},\quad
 \partial_\kappa E_\kappa V\simeq9.54361969992102\,10^{-5},\quad
 \partial_\kappa E_\kappa H\simeq9.91384905007698\,10^{-11}.
\]
The differentiated conditional quotient \(\partial_\kappa(EH/EV)\) is also strictly positive, in \((5.0198287060618,5.0198287060620)\,10^{-11}\). Derivatives with respect to the local physical \(\beta\) multiply by 6 while this flat exterior is frozen. This last positive number retains the actual signed vacuum denominator on the **restricted fixture**, not an unrestricted determinant scale and not an actual full Ward read.

Run `node check_n36_ap_seam_haar_pole_and_response.mjs`. The script encloses \(\pi\) by Machin's formula and alternating series, uses first-quadrant trig Taylor enclosures on the actual \(36^4\) Fourier mesh with multiplicities, preserves AP folds, and uses fixed-point outward arithmetic at integer scale \(10^{48}\). \(\log36=4\,\operatorname{atanh}(5/7)\) is enclosed by a positive convergent series. No dense physical inverse, Fourier fit, floating point pivot determination, or physical Pfaffian division enters the sign certificate.
