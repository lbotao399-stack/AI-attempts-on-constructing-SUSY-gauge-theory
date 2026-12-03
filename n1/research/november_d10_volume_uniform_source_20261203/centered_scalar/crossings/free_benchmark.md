# Free compact scalar at separated physical times

For the original Wilson stencil at identity links, $x=1+m$, $|m|\le1/2592$, spatial period $N_s$, temporal AP period $N_t$, take a real spatial test $\varphi_y=\varphi(ay)$ on each of two distinct time slices $d$ steps apart. Write $h=\min(d,N_t-d)\ge1$, $s=ah$, $\ell_s=aN_s$. The logarithmic mass-source covariance obeys

$$|C_d^{\rm flat}(\varphi)|\le 24\left(a^3\sum_y\varphi_y^2\right)
 \left(\ell_s^{-1}+\frac{6\sqrt{3}}{\pi s}\right)^3.$$

The bound holds without a positive *physical* gluino mass, at fixed $s>0$ and uniformly as the physical period grows. The power $s^{-3}$ is the scaling of the continuum free dimension-three scalar after a spatial convolution. The signed orientation, single Majorana degree and physical source convention agree with the pinned regulator. [Wilson stencil and original orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_thermal_pressure_limit.md)

At periodic spatial momentum $p$, write $B_p=x+\sum_i(1-\cos p_i)$, $v_i=\sin p_i$, and $\cosh E=(B_p^2+1+|v|^2)/(2B_p)$. For $1\le d<N_t$ the inverse on that momentum is

$$S_d(p)=\frac{e^{-d E}F_+ -e^{-(N_t-d)E}F_-}{1+e^{-N_tE}},\qquad
 F_\pm=\frac{(B_p-\cosh E)I-i\gamma\cdot v\pm\gamma_0\sinh E}{2B_p\sinh E}.$$

This follows by Fourier inversion of the scalar denominator $2B_p(\cosh E-\cos q)$ and the inverse Wilson numerator, followed by the alternating winding sum for the actual AP seam. When $p=m=0$, direct inversion on the AP frequencies gives $S_d=\gamma_0/2$ at distinct times. The scalar dispersion implies $(B_p-\cosh E)^2+|v|^2=\sinh^2 E$, so $\|F_\pm\|\le1/B_p$. In particular $\|S_{\pm d}(p)\|_{\rm HS}\le4e^{-h E}/B_p$; the four-spin Hilbert–Schmidt norm costs at most two times the operator norm.

For the energy comparison take principal representatives $p_i\in[-\pi,\pi]$. With $w_i=1-\cos p_i$, the numerator of $2B_p(\cosh E-1)$ equals $m^2+2x\sum_i w_i+2\sum_{i<j}w_iw_j\ge(4x/\pi^2)|p|^2$. Also $B_p<8$, $\cosh E<6$ throughout the cap and $\cosh E-1\le E^2\cosh E/2$. These inequalities give $E\ge |p|/12$. By $|p|\ge \sum_i|p_i|/\sqrt{3}$ and the integral bound for the decreasing geometric tail on either half-line,

$$N_s^{-3}\sum_{p}e^{-2hE}\le\left(N_s^{-1}+\frac{6\sqrt{3}}{\pi h}\right)^3.$$

For separated logarithmic mass perturbations the relative Majorana Hessian equals $-3x^2/2$ times the four-spin trace of a product of the two inverse kernels, with both spatial test multipliers. The factor three counts adjoint colors and the half is the Pfaffian derivative. At each spatial displacement $r$, bound $\sum_y |\varphi_y\varphi_{y+r}|\le\sum_y\varphi_y^2$. Apply Cauchy–Schwarz to the two Hilbert–Schmidt kernels in $r$ and Parseval to both in $p$. Since $B_p\ge x$, this yields the stated factor 24 and bound. For a separated physical temporal smearing, sum the remaining temporal factors with their $a$ weights. For distinct spatial tests the product of their lattice $L^2$ norms replaces the squared norm by the same translation estimate.

## Flat-link obstruction at zero mass

Keep $m=0$ but give the adjoint temporal holonomy angle $\pi-\epsilon$; spatial links stay identity. The identity-action gauge fields preserve the original AP seam. The neutral color retains its antiperiodic phase, while the charged color lines have twisted temporal phases $e^{\pm i\epsilon}$. In each charged zero-spatial-momentum mode the small frequency is $q=\pm\epsilon/N_t$. Here $D^{-1}(q)=I/2-i\gamma_0\cot(q/2)/2$. Its singular part in the site-space time kernel is $-i\gamma_0e^{iqd}/(\pm V_s\epsilon)$ up to convention-dependent unitary transport. This phase cancels in the backward product. Every other Fourier mode remains bounded at fixed $N_s,N_t$. The original conditional logarithmic mass Hessian therefore satisfies

$$C_d^{U}(\varphi)=\frac{4}{\epsilon^2}\left(V_s^{-1}\sum_y\varphi_y\right)^2+O_{N_s,N_t,\varphi}(\epsilon^{-1}).$$

Both charged colors have four spins, and their combined sign and multiplicity are fixed by the negative half in the Majorana Hessian. The flat oriented Pfaffian vanishes as $\epsilon^4$, so the fixed-background normalized pole leaves finite undivided insertions. This construction sharpens the known zero-action singular-gap obstruction for the particular two-source observable. It applies at $m=0$. The companion `separated_scalar_absolute_obstruction.md` gives a different obstruction at **every negative mass** in the cap and involves genuine open sets in the unrestricted gauge integration. [Pinned flat holonomy and dispersion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_flat_thermal_holonomy_gap.md)

Run `python3 -I -B replay.py`. The direct AP Matsubara matrices and residue expressions agreed to $2.56\times10^{-15}$ on 64 momenta, the two cap endpoints and zero mass, and seven distinct lags. A separate exact rational-unit-phase time-stencil inversion at $N_s=2,N_t=4,d=2$, $\varphi=\delta_0$, reproduced the winding expression and $\lim_{\epsilon\to0}\epsilon^2 C_2=1/16=4/8^2$. The checker SHA-256 is `a3d06a4ac2fe5f870cfbaf6c345c7293f4b5aaaaaa6da6b8b532e48bcf2a539c`.
