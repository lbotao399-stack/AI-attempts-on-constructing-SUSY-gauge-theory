# N=42: sharpen the actual root enclosure at unchanged g1

**Scope.** The same original compact Wilson–Majorana fixed-bare root, fixed period N=42, t=14, and real mass strip J=[−1/2592,0]. The coupling threshold g1 is **not changed**, and the narrowness below does not apply at practicable g, to an output coupling, or for varying N. Input proofs are [real signed vacuum matching](ward_vacuum_measure_matching.md), [real six-source comparison](ward_N42_full_source_symbolic_threshold.md), [complex-mass derivative threshold](ward_N42_mass_slope_certificate.md), and [leading rational root/physical perturbation transfer](ward_N42_bare_root_limit.md). Nothing is inferred from a new decimal fit.

## Use the real unlogged comparison for values, and keep complex price only for derivatives

Set \(n=6V\), \(D=9V-3\), and \(L=\log(1/g)\), retaining the exact common signed denominator factor \(B_0=K_NP_m(1)g^D L\). The existing verified real value residuals have constants

$$
 C_v=310+189^n C_{\mathrm{co}}/K_N,\qquad
 C_s=2\cdot 10^{70}N^8 189^n
       +24\cdot2^D C_{\mathrm{co}}N^8 189^n/K_N .
$$

These are the **real** unlogged estimates, including actual omitted core, chart weighting and exterior; they do not require complex mass. The stricter actual root theorem chose

$$
 g_1=\min\{r_*^2,\exp[-10^5\max(C_v^c,C_s^c)]\}
$$

using identical \(C_v^c,C_s^c\) except replacing \(189^n\) by \(252^n\). That replacement pays the weaker free Pfaffian floor needed on an entire complex mass disk (real free gap \(1/21\), complex-disk gap \(1/28\)); Cauchy's derivative proof still uses it. The **physical root at real m**, however, does not need the paid complex disk when estimating its function value at that point.

Let \(p=189^n/252^n=(3/4)^n\). Exactly \(C_s=p C_s^c\); neither \(C_v=p C_v^c\) nor a relative bound on the standalone constant 310 is true. Instead \(C_v\le C_s\) directly by comparing both the leading constants and the exterior terms; \(2\cdot10^{70}N^8 189^n>310\) and \(24\cdot2^D N^8>1\). Hence for every \(g\le g_1\), without changing the interval or re-pricing the determinant derivative,

$$
 |E_Z|,|E_j|\le C_s/L\le 10^{-5}p
$$

on real J. Here the raw residuals \(E_Z,E_j\) are normalized by the exact same \(B_0\), and \(C_j=(a_j+E_j)/(1+E_Z)\) yields the actual six scaled channels. This is an existing true unlogged radial comparison applied to the correct real domain, not an \(O(1/L)\) asymptotic substituted as a numerical value. In particular, since \(|a_j|<203\),

$$
 \Delta_{\rm real}(L)
 := \min\!\left\{
     \frac{204p}{10^5-p},\ 
     \frac{C_s+203C_v}{L-C_v}
    \right\}
 \quad\text{bounds}\quad
 \max_j |C_j-a_j| .
$$

The second bound records real quantitative convergence; the first confirms the gain at the **same** named coupling. Its predecessor used the complex constants for values and had cap \(204/99999\).

## Physical uncertainty improvement and unchanged rational bracket

The previous outward leading slopes and whole-strip value caps are unchanged: \(H_{\rm lead}'>290000\) and the sum of the four leading factors entering H is <213. Thus at the unique actual fixed-bare zero,

$$
 |m_*(g)-m_\infty|\le
 \frac{213\Delta_{\rm real}(L)+2\Delta_{\rm real}(L)^2}{290000}
 \le p\,\frac{24140221}{16110788890500}
 <p\cdot1.5\cdot10^{-6}.
$$

The last non-strict intermediate inequality uses \(p\le1\), \(10^5-p\ge99999\), and the quadratic residual obeying \(p^2\le p\). This improves the proven physical displacement margin by **more than 10×** (\((3/4)^9<1/10\) and \(n\ge9\)); in fact N=42 has \(n/9=2,074,464\), yielding a far smaller symbolic cap. This extraordinary improvement is from the already enormous threshold budget on complex mass, not a simulation of the original signed integral.

The verified directed refinement in ward_N42_bare_limit_interval.log places \(m_\infty\) strictly inside the rational interval

$$
 \left[
 \frac{-265248771531793486119466621}{10^{30}},\
 \frac{-265248771531793486119466619}{10^{30}}
 \right].
$$

More specifically its verified directed sub-interval is inset from **both** displayed endpoints by more than \(1/(2\cdot10^{30})\); this check uses the existing outward log values, not precision recomputation. Already \(n\ge225\) gives \(p<10^{-25}\) via the same rational ninth-power inequality, and \(p\cdot1.5\times10^{-6}<1/(2\cdot10^{30})\). Consequently the above **same width-2e−30 rational bracket also encloses the actual physical finite-g fixed-bare root** for every \(0<g\le g_1\). This is an analytic displacement certificate at a tiny symbolic domain, not an evaluation of a finite-g integral to thirty digits. No narrower leading calculation is needed.

The dominant constant at any materially less conservative \(g\) still comes from the channel exterior after the curvature power pays \(g^{-2}\), specifically \(24\cdot2^D N^8 189^n C_{\rm co}/K_N\) in the real source ledger. Dominance in this stated ledger is literal: \(L_W>10^{10}\), hence \(C_{\mathrm{co}}>10^{10D}\), whereas \(K_N<10^{20V}\) already follows from its finite product, \(s(k)>4/441\) at nonzero k, \(2\pi<10\), and the volume prefactor. This is provenance for the weak practical threshold, not an obstruction to future sharper estimates. There is still no computed signed first \(1/L\) correction, no practical larger threshold, and no fixed-output claim.

Run: python3 -I -B ward_N42_same_threshold_fixture.py

The fixture pins and parses the archived outward leading replay, checks both exact inset margins and all rational displacement cuts. It does not recalculate any Ward source or update the original g1.
