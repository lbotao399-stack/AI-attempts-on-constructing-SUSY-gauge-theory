# An actual N=36 complete-Haar one-bond spectral trace with its original Pfaffian

This is a finite, certified, genuinely non-Pf-neutral measurement of \(H=\gamma_5D\), the physical AP Wilson operator (not an odd transfer Hamiltonian). Use the smallest even, \(3\)-divisible cutoff \(N=36\) allowed by the existing campaign restrictions, the prescribed \(\beta=4\log36\), and the **explicit** real log-pole-scale mass \(m=-1/344\), not claimed to solve Ward matching. Fix all real fundamental links identity except one spatial bond, which is integrated over its **whole compact Haar support** with every original Wilson plaquette, its original full positive AP Majorana Pfaffian, and no proxy factor. Use spectral probe \(\eta=1/19\), on the scale of \(\sqrt{\log36}/36\). This is a conditional submodel, not the ambient result and not a signed current overlap claim.

## Exact orbital reduction from the full \(N^4\) AP symbol

For original momenta periodic spatial and AP temporal, put \(A=m+\sum_\mu(1-\cos p_\mu)\), \(E^2=A^2+\sum_\mu\sin^2p_\mu\), and let brackets denote the exact \(N^{-4}\) average over this full mesh. Let
\[
 h_z=\left\langle\frac{A\cos p_1-\sin^2p_1}{E^2-z^2}\right\rangle,\qquad
 q_z=\left\langle\frac1{E^2-z^2}\right\rangle.
\]
The free shifted inverse of \(D-z\gamma_5\) is \([D^\dagger+z\gamma_5]/(E^2-z^2)\) on each momentum. Set the active spatial endpoints to \(x,x+\hat1\). The original directed hopping difference factors through \(X=P^-_1|x\rangle+P^+_1|x+\hat1\rangle\), \(Y=\langle x+\hat1|P^-_1+\langle x|P^+_1\), and \(B=(I-R)P^-_1+(I-R^\top)P^+_1\), where \(R\) is the true adjoint group rotation of the fundamental link. The \(N^4\)-mesh phases of \(X,Y\) in the diagonal spin blocks produce \(A\cos p_1-\sin^2p_1\) by even pairing of \(p_1,-p_1\). The other kinetic components are odd and sum out on the original physical mesh; the cross-spin \(z\gamma_5\) phases cancel exactly. Hence the exact 12-dimensional compression is \(K_z=YG_zX=h_zI+z q_z\gamma_5\), scalar in color.

Write the fundamental angle \(\theta\in[0,\pi]\), \(u=4\sin^2\theta\). The two charged colors see the adjoint eigenvalues \(r,r^{-1}=e^{\pm2i\theta}\), so for each charged sector the two spin weights \(b_-=1-r,\ b_+=1-r^{-1}\) obey \(b_-+b_+=b_-b_+=u\). The neutral color has \(B=0\). Since \(\gamma_5\) exchanges the two spin eigenspaces of \(\gamma_1\), each charged two-spin determinant is
\[
 \Delta_z=1+u(h_z+h_z^2-z^2q_z^2).
\]
There are two copies in spin and two in charged color, so the determinant ratio is \(\Delta_z^4\). The **actual** relative oriented Pfaffian is \(\Delta_z^2\), fixed by its value one at the identity link and analytic continuation (there is no absolute square-root substitution). At \(z=0\), \(\Delta_0>0\) on the full radial support as directly certified by \(A_0=h_0+h_0^2>-1/4\). The true normalized Haar radial law is thus
\[
 d\nu_0(\theta)\ \propto\ e^{6\beta\cos\theta}\,
       \sin^2\theta\,(1+u A_0)^2\,d\theta .
\]
The factor six is the full set of incident physical fundamental Wilson plaquettes. Global gauge conjugation makes this entire conditional measurement radial, so using Haar \(\sin^2\theta\) loses no angular/source dependence for this scalar spectral trace. The corresponding Pf-neutral comparator deletes only the nonconstant square, precisely the invalid approximation being tested.

## Real spectral trace and certified nonneutral correction

For \(h=h_{i\eta}\), \(q=q_{i\eta}\), put \(A_\eta=h+h^2+\eta^2q^2\). Exact log differentiation of the **shifted reader**, with the original \(d\nu_0\) held fixed, gives
\[
 \mathcal R_\eta=
 \mathbb E_{\nu_0}\operatorname{Tr}(H^2+\eta^2)^{-1}
 =
 12N^4 q+\frac{4A_\eta'}{\eta}\,
       \mathbb E_{\nu_0}\frac{u}{1+uA_\eta} .
\]
In particular the relative trace is evaluated directly, not by subtracting two large approximate total traces. For \(h_2=\langle(A\cos p_1-\sin^2p_1)(E^2+\eta^2)^{-2}\rangle,\ q_2=\langle(E^2+\eta^2)^{-2}\rangle\),
\((4/\eta)A_\eta'=8[q^2-(1+2h)h_2-2\eta^2q q_2]\), the same original AP mesh. The factor is certified positive (\(\simeq0.02353052824508\)). Moreover the true radial expectation is strictly less than the Pf-neutral expectation even without numerics: the multiplier \((1+u A_0)^2\) is strictly decreasing in \(u\), while \(u/(1+uA_\eta)\) is strictly increasing, so their covariance under the true positive Wilson–Haar baseline is negative by symmetrizing an independent pair. This explicitly proves the absolute equilibrium statistic cannot be treated as Pf-neutral.

Fixed-point outward intervals give
- free trace about \(1721664.67752109\);
- **true** conditional full-Haar trace correction to free in \([0.00322841122226,0.00322841122491]\);
- incorrectly Pf-neutral correction in \([0.00323715363766,0.00323715364030]\);
- their positive separation in \([8.7424127658,8.7424180233]\cdot10^{-6}\).

The standalone replay `check_Wilson_N36_one_link_true_weight_spectral_trace.mjs` sums all \(36^4\) original momenta by exact reflection multiplicities (checked), using outward Machin and cosine Taylor intervals. The true radial moments follow the positive even series for \(e^{6\beta x}\) with Haar \(x=\cos\theta\), weight \((1-x^2)^{1/2}\); the normalized powers of \(u=4(1-x^2)\) use the exact beta-integral recurrence. All tails are directed (radial j-tail ratio \(<1/10\); angular inverse geometric remainder from \(4|A_\eta|<1/15\)); \(\beta=16\operatorname{atanh}(5/7)\) is also interval-enclosed. Its 18 grouped physical/interval assertions include the actual non-Pf-neutral separation; they are not independent test configurations. A full true positive **trace** differs from free, but that does not establish a nonzero mixed separated native supercurrent, a same-chart Ward root or ambient resonance occupancy. The more general identity and high/low Chebyshev comparison specify what extra mixed signal must be measured.
Independent review confirmed the charged compression, relative oriented Pf square, actual Wilson-Haar measure and monotone comparison. The reported correction is a genuine conditional trace, not the signed separated mixed current.