# Mesoscopic complex mass discs along one native signed history

Use the strict-strip retained-zero setup, real extensive profile calendar and unchanged angular flags of [the extensive scalar history](RG_EXTENSIVE_NATIVE_SCALAR_HISTORY.md). Work on an allowed real segment \(q_s=q_0+sv\), \(s\in I\), deterministic real \(v\ne0\), of length \(\ell\). All AP signs, transports, terminal contact, lift, tags and noises are those of this one native history. Write \(\Phi(s)=\log Z_+(q_s)\) for the positive angular pressure, \(Z(q_s)\) for the original signed normalizer, and \(g_s=\frac12\operatorname{Tr}(A_{q_s}^{-1}B)\), \(B=\sum_xv_xP_x\), for the per-history real scalar score. Put
\[
 K=C[1+\log(1+\beta)+\beta^2/N^4]\|v\|_2^2,\quad
 M=C'\|v\|_1,\quad D=2M/\ell+2K .
\]
Constants may be chosen uniformly on the same fixed strip/depth range. The [contact Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md) gives the pointwise bound \(K\) for the absolute complex log-Pfaffian second derivative whenever the real part of the parameter lies in \(I\); the same sandwiched inverse contracts since \(\mathrm{Re}\,A_z=A_{\mathrm{Re}\,z}^{\rm Herm}\succeq H_U\). A harmless factor from Taylor's integral is kept below. The actual angular slope obeys \(|\Phi'|\le M\) by the extensive source theorem's local diagonal estimate, uniformly on this path.

## Good centers for centered exponential moments, not just variance

For real centers the **exact** positive angular Hessian is \(\Phi''=\mathrm{Var}_{+,s}(g_s)+\mathbb E_{+,s}\partial_s g_s\), with \(|\partial_sg_s|\le K\) pointwise. Thus for \(V(s)=\mathrm{Var}_{+,s}(g_s)+K\ge|\Phi''(s)|\),
\[
 \int_I V(s)\,ds\le2M+2K\ell = D\ell.
\]
Let \(0<r\le\ell/4\). On the middle half of \(I\) set
\[
 b_s=\int_{-r}^{r}(r-|u|)V(s+u)\,du .
\]
By Fubini its integral over this middle half is at most \(r^2D\ell\). Accordingly at least half of the middle half has \(b_s\le4Dr^2\). For every such center and real \(|x|\le r\),
\[
 |\Phi(s+x)-\Phi(s)-x\Phi'(s)|\le b_s .
\]
This uses the entire real segment in its actual normalizations; no assumption bounds variance at an arbitrarily chosen mass.

For complex \(|z|\le r\), write \(p(A_{q_{s+z}})/p(A_{q_s})=\exp(zg_s+R_s(z))\) on each positive-reference history, with the analytic logarithm continuous from zero and \(|R_s(z)|\le Kr^2/2\). This follows by integration along the complex segment, whose real coordinates are allowed by construction. At a real endpoint \(x=\pm r\), \(R_s(x)\) is real. Reweight exactly inside the same positive angular family to bound the two centered exponential moments:
\[
 \mathbb E_{+,s}e^{\pm r G_s}\le e^{b_s+Kr^2/2},\qquad G_s=g_s-\Phi'(s).
\]
Indeed \(E_{+,s}e^{xg_s+R_s(x)}= Z_+(q_{s+x})/Z_+(q_s)\), and \(E_{+,s}G_s=0\). This step uses exponential moments at both real endpoints, not merely a Chebyshev bound.

For all \(|z|\le r\), the scalar inequalities
\[
 |e^{zG}-1-zG|\le e^{r|G|}-1-r|G|\le e^{rG}+e^{-rG}-2
\]
follow from the exponential series and \(e^{-w}\ge1-w\) for \(w\ge0\). Log convexity (or Holder) also bounds \(E e^{(\mathrm{Re}\,z)G_s}\le e^{b_s+Kr^2/2}\). Therefore
\[
 \left|e^{-z\Phi'(s)}Z_+(q_{s+z})/Z_+(q_s)-1\right|
 \le 2(e^{b_s+Kr^2/2}-1)+(e^{Kr^2/2}-1)e^{b_s+Kr^2/2}.
\]

## Restore the original signed normalizer at the *shifted real center*

Let \(z=x+iy\). Apply the [native imaginary-source restoration](RG_NATIVE_IMAGINARY_MASS_WINDOW.md) with real background \(q_{s+x}\), **not** \(q_s\). Its positive comparison uses the real angular law at \(q_{s+x}\), so the bound does not pay \(\exp(CM|x|)\) for an extensive score tilt beyond its true pressure ratio. Explicitly, the complex holomorphic expansion of the angular removal costs at most \(|p(A_{q_{s+x+iy}})|[(1+C\delta)^{6|E|}-1]\) on each history. The imaginary variation has \(|p(A_{q_{s+x+iy}})|/p(A_{q_{s+x}})\le e^{Ky^2/2}\); its linear trace term is purely imaginary. The original real tail bound at \(s+x\) is uniform on the whole segment. Thus
\[
 \left|e^{-z\Phi'(s)}\frac{Z(q_{s+z})-Z_+(q_{s+z})}{Z_+(q_s)}\right|
 \le C e^{-c\beta^2}\exp(b_s+Kr^2/2).
\]
The shift is necessary: weighting the bad boxes by \(e^{xG_s}\) under the center law without controlling its joint tails would not justify the estimate. None of the inverses above divides by the signed Pfaffian.

Choose \(r=\min\{\ell/4,c_0 D^{-1/2}\}\) with fixed sufficiently small \(c_0\). On at least one quarter of \(I\), for large \(N\), the preceding bounds imply \(|e^{-z\Phi'(s)}Z(q_{s+z})/Z_+(q_s)-1|\le1/4\) for the entire complex disc. After replacement of the center normalizer by \(Z(q_s)\) (relative error \(O(e^{-c\beta^2})\)), the original signed normalizer has an analytic logarithm with the linear angular pressure removed and uniformly bounded there. Cauchy then gives, for \(k\ge2\), \(|(d/ds)^k\log Z(q_s)|\le C k! r^{-k}\) at each such center (one may restrict to a slightly smaller disc). These are higher connected derivatives with the original signed normalization, including coincident-site source terms, not logarithms of fixed-field scalar masses.

For a deterministic unit block direction on \(M_{\rm sites}\) sites and a real segment of length of order \(1/\beta\), this gives \(r\gtrsim\min\{\beta^{-1},(\beta M_{\rm sites})^{-1/2}\}\). For \(M_{\rm sites}\gg\beta\), this is a **complex disc**, not only a vertical line, at scales larger than the old \(\ell^1\)-based \(M_{\rm sites}^{-1}\) disc. All sites or any fixed slowly varying profile may be used. Neither a full-strip zero-free theorem, an estimate at a specified critical center, a summable covariance, nor continuation through the pole follows. No gate closure or ledger change.

[Exact rational replay](check_rg_native_complex_mass_discs.mjs).
