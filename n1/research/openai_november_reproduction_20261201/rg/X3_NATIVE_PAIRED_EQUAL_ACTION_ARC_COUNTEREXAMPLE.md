# Equal-action, equal-Pf, exactly mass-matched histories can give opposite AP rate

This is an explicit native counterexample to controlling only the coarse *total* log mass, even with exact Pfaffian equality and all-order tuning. It uses the time-dependent planar Wilson histories of X3_NATIVE_TIME_REFLECTED_LOG_HISTORIES.md, not a transfer toy.

Take \(N=12L\), \(L\) large, \(d>0\) fixed and choose two nonflat angles with \(w_\pm=(b\pm d)/\beta>0\), \(b>d\). Keep the actual fixed mass
\[
 m=-b/\beta+\sqrt{1+(d/\beta)^2}-1 .
\]
Then \(a_\pm=\sqrt{1+(d/\beta)^2}\pm d/\beta=e^{\pm\lambda}\) with \(\lambda=\operatorname{arsinh}(d/\beta)\asymp\beta^{-1}\). On a time-palindromic actual background \(h\), start with plus on the first \(3L\) and last \(3L\) sites and minus otherwise. Optionally enforce also \(h_{4L}=h_{6L}=+\) by swapping two pairs of reflection-matched sites. Specifically change to plus the pairs \(\{4L,8L-1\}\) and \(\{6L,6L-1\}\) and to minus the pairs \(\{1,12L-2\}\) and \(\{2,12L-3\}\), avoiding marks for \(L\ge3\). Then \(h_0=h_{4L}=h_{6L}=h_{10L}=+\); this option matches the exact source amplitudes in the paired history below. The plus count stays exactly \(6L\).

Set \(h'_t=h_{t+6L}\), with time indices cyclic. Half-translation commutes with reflection \(t\mapsto12L-1-t\), so the second history is again palindromic. It is the exact same native gauge configuration up to time translation, and its full Wilson action is identical. The complete orientation-positive AP Pfaffians are equal: antiperiodic time translation on the physical fermion space conjugates the original operator after accounting for wrap signs; it preserves determinant, hence Pf magnitude, and both Pf signs are positive from the exact palindromic full transfer proof. Equivalently full monodromies for different time origins are conjugate. Both total log sums are exactly zero under the same single constant bare mass, and the complete histograms match.

Use the same original physical decorated spatial mark at times \(0,4L\), with nonwrapping oriented AP interval \([0,4L]\), and keep the sources fixed (do not translate along with the gauge configuration). Before the optional edits the plus-minus counts on that arc are \(2L-1\) and \(-(2L-1)\), respectively; each local edit can affect the count by at most 2, so afterward
\[
 \sum_{j=0}^{4L}\log a_j(h)=(2L+O(1))\lambda,\qquad
 \sum_{j=0}^{4L}\log a_j(h')=-(2L+O(1))\lambda .
\]
The exact AP denominator is 2 for both. With the optional edits, the exact positive native source coefficients at both marks agree, not just in order. Thus one complete marked inverse is \(\asymp\beta^{-3}\exp[-(2L+O(1))\lambda]\) and the other \(\asymp\beta^{-3}\exp[+(2L+O(1))\lambda]\), with ratio \(\exp[(4L+O(1))\lambda]\). The same ratio holds for the actual signed integrand \(e^{-S_W}\operatorname{Pf}\,T\). There is no cancellation between the two signs, but the exponential separation invalidates any stable calibrated reading from total-log matching alone.

This also rules out a uniform Lipschitz bound for the scaled physical-clock marked inverse in a coarse statistic invariant under time translations, even if the statistic includes the complete Pfaffian, the action, all cyclic local pattern counts and the exact global mass. A native coarse condition must track the fixed-clock **selected arc log sum** (and for generic non-Abelian histories, its ordered matrix analogue plus endpoint sources), with actual coupling/variance at that clock. This is not an assertion about the probability of either structured background under the full ambient gauge law.
