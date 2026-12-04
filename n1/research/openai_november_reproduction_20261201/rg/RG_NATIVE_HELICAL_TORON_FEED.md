# Non-Abelian high Wilson mode generates an actual toron under exact re-anchoring

Use the original Wilson staples in RG_NATIVE_TRANSVERSE_ANCHOR_OBSTRUCTION.md and the same spatial lattice and oriented AP Majorana convention. This tests deterministic simultaneous normalized staple replacement (with group-geodesic relaxation), not an ensemble RG, a change in its signed law, or a proof of a Ward sign. It shows why retaining low *linear* transverse link modes is not enough; the high mode also feeds a coarse holonomy at second order.

Take \(N\) divisible by four and \(k=2\pi j/N\); in the example \(k=\pi/2\). Let \(s=x_2\) and write unit quaternions
\[
 U_1(x)=q_s=\cos\theta+\sin\theta\,n_s,\qquad
 n_s=\cos(ks)\mathbf i+\sin(ks)\mathbf j,\qquad
 U_2(x)=p=\exp(\phi\mathbf k),\qquad U_0=U_3=1 .
\]
The latter direction labels represent the two untouched directions; only the 1–2 plane is used. Put \(\Omega=k+2\phi\). The six native oriented staples for direction 1 sum to \(4q_s+p q_{s+1}p^{-1}+p^{-1}q_{s-1}p\). Its scalar part is \(6\cos\theta\) and its vector part is \((4+2\cos\Omega)\sin\theta\,n_s\). The two nontrivial direction-2 staples are \(q_s p q_{s+1}^{-1}\) and \(q_s^{-1}p q_{s+1}\). After factoring out \(p\) on the right their sum cancels both order-one vector terms, leaving a fixed \(\mathbf k\)-component \(-2\sin^2\theta\sin\Omega\). Including the other four staples, the exact direction-2 sum is
\[
 [\,6-2\sin^2\theta(1-\cos\Omega)-2\mathbf k\sin^2\theta\sin\Omega\,]p.
\]
The other two staple sums are exactly six times the identity. Thus the class is invariant, not an ansatz substituted after a general update.

For a fixed geodesic relaxation \(0<\alpha\le1/2\), use \(U_\ell'=U_\ell(U_\ell^{-1}F_\ell)^\alpha\) on its small-angle branch, with \(F_\ell\) the original normalized staple. The exact nonlinear update is
\[
 \theta'=(1-\alpha)\theta+
 \alpha\,\arctan\!\big((2+\cos\Omega)\tan\theta/3\big),\qquad
 \phi'=\phi-\alpha\,\arctan\!\frac{\sin^2\theta\sin\Omega}{3-\sin^2\theta(1-\cos\Omega)} .
\]
No smoothing, Fourier projection or gauge-fixing is inserted between iterations. This is a direct fixed geometry update, as opposed to the true sign-weighted RG flow.

At \(\alpha=1/2,k=\pi/2,\phi_0=0\), the linear high-mode multiplier is \(r=5/6\), but \(\phi'=\phi-\theta^2/6+O(\theta^2|\phi|+\theta^4)\). The recurrence is stable for sufficiently small \(\theta_0\): choose a small rectangle in which \(|\theta'|\le q|\theta|\) for \(5/6<q<1\) and \(|\phi'-\phi|\le C\theta^2\), and start small enough that summing this inequality stays inside. Then \(\theta_j\to0,\ \sup_j|\phi_j|=O(\theta_0^2)\) and \(\theta_j-r^j\theta_0=O(jq^{j-1}|\theta_0|^3)\) by the recurrence. Summing the \(\phi\) increments yields
\[
 \phi_\infty=-\frac{1/6}{1-(5/6)^2}\,\theta_0^2+O(\theta_0^4)
 =-\frac6{11}\theta_0^2+O(\theta_0^4).
\]
This constant direction-2 link defines a nontrivial spatial Wilson holonomy \(\exp(N\phi_\infty\mathbf k)\) for any fixed finite \(N\) and sufficiently small nonzero \(\theta_0\). Its conjugacy class cannot be erased by a periodic gauge transformation; all final plaquettes are nevertheless identity. At the initial configuration the toron was exactly zero. Thus a high-band projection applied before the anchor history would miss a true output variable, even though the projected high-mode geometry contracts. The linearized total mismatch \(A\cdot L(24-L)A\) only sees the nonzero-curvature sectors, and does not record this nonlinear curvature-to-holonomy transfer. This is a reason to preserve independent holonomy variables in addition to the low transverse and mismatch fields.

## Native AP sea and mass contact distinguish the flat toron from the identity

Even if one subsequently integrates the toron, it cannot be replaced by the identity on the basis of local Wilson action. At the final flat toron with arbitrary small \(\phi\), use the genuine native AP momenta in time and periodic gauge/fermion directions otherwise. For fixed \(p_\perp=(p_\mu)_{\mu\ne2}\), put
\[
 c=m+4-\sum_{\mu\ne2}\cos p_\mu,\quad
 s^2=\sum_{\mu\ne2}\sin^2p_\mu,\quad
 \zeta=(c^2+1+s^2)/(2c),\quad
 r_\perp=\zeta-\sqrt{\zeta^2-1}.
\]
For \(m>-1\) one has \(c>0\); AP time implies \(\zeta>1\) in the stated lattice. The two charged colors have \(p_2\) shifted by \(\pm2\phi\). For each choice the free spin-squared eigenvalue is \(c^2+1+s^2-2c\cos(p_2\pm2\phi)\). Multiplying over the genuine native spatial mesh uses the exact compact identity
\[
 \prod_{j=0}^{N-1}(1-2r\cos(2\pi j/N+\eta)+r^2)
 =1-2r^N\cos(N\eta)+r^{2N}.
\]
The neutral color cancels from the ratio. With \(A_\perp=r_\perp^N,\ \Theta=2N\phi\), the oriented original Majorana sea is therefore exactly
\[
 \frac{\mathrm{Pf}(M_\phi)}{\mathrm{Pf}(M_0)}
 =\prod_{p_\perp}
 \left[\frac{1-2A_\perp\cos\Theta+A_\perp^2}{(1-A_\perp)^2}\right]^2 .
\]
Indeed each four-spin Dirac determinant contributes the square of its spin-squared eigenvalue, the two charged colors coincide after taking the compact product, and the oriented Pfaffian is the positive continuous square root relative to flat. AP time guarantees no zero on this flat toron path. In particular the ratio is **strictly greater than one** at any \(\Theta\not\equiv0\bmod2\pi\). This compares Pfaffians of two actual compact fields; it does not identify the original conditional Pfaffian with the final one after a coarse update.

At fixed \(\phi\) the complete original uniform bare-mass insertion is exactly given by the logarithmic derivative of this ratio:
\[
 \partial_m\log\!\frac{\mathrm{Pf}(M_\phi)}{\mathrm{Pf}(M_0)}
 =4(1-\cos\Theta)\sum_{p_\perp}
       \frac{(1+A_\perp)\,\partial_m A_\perp}
            {(1-A_\perp)(1-2A_\perp\cos\Theta+A_\perp^2)},\qquad
 \partial_m A_\perp=-\frac{N A_\perp}{\sqrt{\zeta^2-1}}\,
          \frac{c^2-1-s^2}{2c^2}.
\]
The site mass insertion at these translation-invariant final fields is \(N^{-4}\) times the uniform derivative. Holding \(\phi\) fixed is essential: the formula differentiates the native mass source, not the rule used to choose the final holonomy. The sign of the derivative is not inferred term by term, and no claim is made that this example forces an order-one effect on the running trajectory; the actual \(r_\perp^N\) are retained. Thus both Wilson-identical final fields and contracted linear high modes can still differ in native AP sea/source data. At infinitesimal \( \theta_0\) this sea sensitivity starts at order \(\theta_0^4\), since \(1-\cos\Theta=O(N^2\phi^2)\) and \(\phi=O(\theta_0^2)\) at fixed \(N\).

The standalone verifier checks literal oriented \(SU(2)\) staple words using rational quaternion coordinates, the compact sea factor algebra, and the exact accumulated quadratic coefficient: 5,492 equalities. It does not measure the relative distribution of the toron or any Ward signal. No score change.


## Scaling of the same native sea at a fixed compact output holonomy

These sea formulas distinguish the scale where recording the toron matters from a massive short-range comparator. Let \(w_\mu=1-\cos p_\mu\) for the three transverse momenta and \(W=\sum w_\mu\). For \(-1/2\le m\le 1/2\),
\[
 2c(\zeta-1)=(m+W)^2+s^2
 =m^2+2(1+m)W+2\sum_{\mu<\nu}w_\mu w_\nu
 \ge m^2+W .
\]
The compact range of \(c,\zeta\) and the inequality \(1-\cos p\gtrsim p^2\) on principal angles yield \(-\log r_\perp=\operatorname{arcosh}\zeta\ge c_0\sqrt{m^2+|p_\perp|^2}\). With AP time, \(N|p_\perp|\ge\pi\), so \(1-A_\perp\) has a fixed positive lower bound. Summing the geometric momentum tails gives \(\sum A_\perp\le C e^{-c_1 N|m|}\), uniformly in \(N\); indeed \(p=2\pi n/N\) with the half-shifted time integer and \(\sum_{n\in(\mathbb Z+1/2)\times\mathbb Z^2}e^{-c|n|}<\infty\). The mass derivative bound \(|\partial_m A_\perp|\le CN A_\perp\) follows from \(|c^2-1-s^2|\lesssim |m|+W\lesssim\sqrt{m^2+W}\) on the same compact set and \(\sqrt{\zeta^2-1}\gtrsim\sqrt{m^2+W}\). Consequently the **complete** native logarithmic ratio and mass derivative satisfy, uniformly for any fixed compact \(\Theta\),
\[
 0\le \log(\mathrm{Pf}_\phi/\mathrm{Pf}_0)\le
 C(1-\cos\Theta)e^{-c_1N|m|},\qquad
 |\partial_m\log(\mathrm{Pf}_\phi/\mathrm{Pf}_0)|\le
 CN(1-\cos\Theta)e^{-c_1N|m|}.
\]
This justifies neglect of the *particular flat final toron comparator* on a strict bare-mass strip with \(N|m|\to\infty\), not of fluctuating holonomy on an actual interacting ensemble or of low-band currents relative to a vanishing denominator.

Conversely, on an actual free native toron sequence with \(Nm_N\to\mu\) and \(2N\phi_N\to\Theta\notin2\pi\mathbb Z\), the full ratio does not tend to one. For every fixed half-shifted spatial-thermal index \(n\in(\mathbb Z+1/2)\times\mathbb Z^2\), Taylor expansion gives \(N\operatorname{arcosh}\zeta\to E_n=\sqrt{\mu^2+4\pi^2|n|^2}\). The exponential majorant just proved and the half-shift guarantee dominated convergence of the logarithms:
\[
 \lim_{N\to\infty}\log(\mathrm{Pf}_{\phi_N}/\mathrm{Pf}_0)
 =2\sum_n\log\left[
 1+\frac{2e^{-E_n}(1-\cos\Theta)}{(1-e^{-E_n})^2}\right]>0.
\]
These are free **background** transfer comparisons at actual native AP normalization, not a claim of a critical bare mass for interacting SYM. As a geometric example, choosing \(\theta_{0,N}=b/\sqrt{N}\) at \(k=\pi/2\) gives \(\Theta\to-12b^2/11\) from the same high-mode relaxation (the recurrence constants are independent of \(N\)). Hence the high mode can tend to zero even in link sup norm but still write a finite compact holonomy, which a critical-scale native free sea actually detects. This limiting comparison concerns the two final flat fields; it makes no assumption about uniform Pfaffian sign of the full high-wave path at such vanishing free gap.
