# B08.5 native magnetic width fixture: exact relative block-phase average

On the true static Cartan fixture, use the original physical literal pair at separation \(t=N/3=bs\), fixed coarse temporal size \(M=N/b\in6\mathbb N\), and native width \(u=2/(b+1)\). The prior exact uncut calculation gives, with \(b\) odd and \(\delta\) the common source offset from its block center,
\[
 c_{\mathrm{width}}(\delta)=C_s
    \left(1-\frac{16\,\delta^2}{(b+1)^2}\right),\qquad
 C_s=\frac{\rho^{s-1}+\rho^{M-s-1}}{(1+y)^2(1+\rho^M)},\quad
 y=\frac{2b}{b+1},\quad \rho=\frac{1-y}{1+y}.
\]
Here the entire formula shares the same strictly positive literal magnetic/clover conversion factor as the original nonzero normalized temporal coefficient, and has not passed through a new filter. At \(s=M/3\), \(C_s<0\) since \(s,M-s\) are even and \(\rho<0\).

For any nonnegative phase weights \(w_\delta\) summing to one, the averaged width coefficient has the sign of
\(C_s[1-16 E_w(\delta^2)/(b+1)^2]\). Hence a center-supported smear whose offset RMS is below \((b+1)/4\) still reverses the original sign. A smear beyond that threshold restores the sign on this static field; the threshold itself gives exact cancellation. Uniform averaging over the \(b\) equally spaced offsets gives the exact multiplier
\[
 \frac1b\sum_\delta\left(1-\frac{16\delta^2}{(b+1)^2}\right)
 = 1-\frac{4(b^2-1)}{3(b+1)^2}
 = \frac{7-b}{3(b+1)}.
\]
For the native ternary sequence this keeps the reversal at \(b=3\) and restores the original sign for \(b\ge9\); the factor tends to \(-1/3\) rather than 1. In particular, the apparent sign pathology of one fixed centered width reader cannot be transported by a translation argument to a phase-averaged width reader. Conversely a positive uniform average gives no pointwise sign near the center. The spread across offsets is of order one in the native normalized clock units at fixed \(M\).

These are **different probe preparations** in the uncut width comparator, not permission to change the contract. Simultaneously translating links, block origin and sources leaves the relative offset fixed, so ambient gauge translation symmetry by itself does not authorize replacing a prescribed relative phase by a uniform average. If the physical observable includes such an average it must be taken before drawing a sign conclusion; if not, keep the original phase. In the true static example the original fine reader is phase-independent, so these distinctions arise entirely from the finite terminal width. None of this changes the actual massless physical average or proves a scale-relative comparison in the interacting law.
