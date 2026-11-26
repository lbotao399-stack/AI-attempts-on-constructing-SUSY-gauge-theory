# A pure-Wilson good-exterior route with a history-paid exception

The [all-exteriors obstruction](hit_conditional_envelope.md) shows why a positive finite \(\beta\) cannot make every one-link conditional concentrate near a small cap. A weaker finite pure-Wilson route can use a favorable staple regime and pay its exceptional exteriors. This does not analyze the marked W5 law.

Let \(h_1,\ldots,h_6\in S^3\) be the six minimizing staple quaternions for the usual nondegenerate 4D stencil. With \(\beta\ge0\) in the normalization \(\exp[(\beta/2)\sum_p\Re\operatorname{tr}U_p]\), the conditional one-link density is proportional to \(\exp(\beta\,U\cdot\sum_jh_j)\). Put \(L=\|\sum_jh_j\|\), \(v=(\sum_jh_j)/L\) when \(L>0\), and \(s=\beta L\). For the witness associated with staple \(h_j\) the good adjoint event contains the spherical cap \(d(U,h_j)\le a=\arcsin(\delta/2)\); the cap at \(-h_j\) only helps. In particular \(L\) merely bounded away from zero is not enough: the product wants to concentrate near \(v\), which can be far from both caps. The companion rational fixture has five staples \(+I\) and one exactly unit noncentral quaternion with components \(999999/1000001,\ 2000/1000001\); its \(L>5.99999\) yet the selected noncentral staple has \(1-v\cdot h_j>10^{-7}\), far beyond the target angle.

## Good exterior bound

The exact identity \(\sum_j(1-v\cdot h_j)=6-L\) makes any one staple alignment automatic only when the total deficit is tiny. Define
\[
 \eta=1-\cos(a/2),\qquad E=\{L<6-\eta\}.
\]
On \(E^c\) every staple satisfies \(d(v,h_j)\le a/2\). By the spherical triangle inequality, \(d(U,v)\le a/2\) implies witness goodness. For \(s\ge1\) the spherical conditional radial measure has density proportional to \(\sin^2 t\,e^{-s(1-\cos t)}\), \(t=d(U,v)\). The unnormalized mass at \(t\ge a/2\), in Haar normalization, is at most
\[
 e^{-s\eta/2}\,\frac{2}{\pi}\int_0^\pi \sin^2 t\,
       e^{-(s/2)(1-\cos t)}\,dt
 \le e^{-s\eta/2}\frac{\pi^{5/2}}{2}s^{-3/2}.
\]
The second inequality uses \(\sin t\le t,\;1-\cos t\ge2t^2/\pi^2\) and extends the resulting Gaussian integral to infinity. The denominator is at least \(8e^{-1/2}(3\pi^3)^{-1}s^{-3/2}\) by integrating \(0\le t\le s^{-1/2}\), where \(\sin t\ge2t/\pi\) and \(1-\cos t\le t^2/2\). The powers of \(s\) cancel. Thus on the good exterior,
\[
 \Pr(\mathrm{bad}\mid U_{\ne e})\le q
 =\min\{1,C\exp[-\beta(6-\eta)\eta/2]\},\qquad
 C=\frac{3e^{1/2}\pi^{11/2}}{16}\simeq167.677.
\]
No independence was used within the staple neighborhood.

## Which exception bound is needed

For any deterministic read-disjoint witness list choose one designated fine link per witness. Let \(H_i\) be the event that the previous witnesses in the list were all bad. Because \(H_i\) does not read the designated link \(e_i\), its one-link bad conditional upper bound is \(q+(1-q)\Pr(E_i\mid H_i)\) by the tower property. Thus \(q\le p/2\) and \(\Pr(E_i\mid H_i)\le p/(2-p)\) suffice, uniformly over positive-probability histories. An ordinary statement that \(L\) is likely large without conditioning on \(H_i\) is not enough. The exceptional exterior explicitly depends on the *other links*, some of which can be read by earlier witnesses, so conditioning cannot be ignored. A missed step would be to estimate the six staples as independent under the Gibbs law. Conversely, a direct witness-alignment estimate may replace the stringent global-staple \(L\) condition since \(\eta\) here guarantees alignment for **all six** at once.

At the current \(\delta=2.668113\times10^{-7}\), \(\eta\simeq2.224633431490325\times10^{-15}\). With the previously derived six-color sufficient \(p\simeq3.103974889701713\times10^{-45}\), the explicit favorable-exterior scale is \(\beta\gtrsim1.622722\times10^{16}\) for this \(q\le p/2\) proof, plus an exception rate of at most \(1.551987444850857\times10^{-45}\) *under every previous-bad history*. Neither is a necessary condition for the physical or even pure-Wilson tail; they are sufficient numbers in a deliberately conservative route. We have not proved the required history-weighted exception estimate at any \(\beta\), nor that the actual incoming W5 body/noise conditional is a six-staple tilt.

Reproduce `python3 hit_robust_staple.py`. The fixture verifies exact misalignment by rational squared inequalities, and the scale evaluator uses a cancellation-free half-angle deficit.
