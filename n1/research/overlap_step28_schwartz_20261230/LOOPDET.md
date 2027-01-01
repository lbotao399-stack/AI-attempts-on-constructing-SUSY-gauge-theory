# Finite periodic determinant behind the vector and ghost trace

[Wilson entries](WILSONFACE.md) · [Regulator](REGULATOR.md) · [Trace](RAWTRACE.md) · [Verification](VERIFY.md)

At a nonzero mass \(h\), set \(p_k=(2\pi/N)\operatorname{label}(k)\).
These are **integer** momenta including the zero mode. For any
\(d\in\mathbb Z\), put \(w=(2\pi d/N)e_j\) and
\(\sigma k=k+de_j\bmod N\). For the vector or ghost jet \(J\), use
one matrix indexed by momentum and polarization with blocks
\[
 D_{kk}=J_0(p_k),\quad
 A_{k,\sigma k}=J_1(p_k+w,-w),\quad
 B_{\sigma k,k}=J_1(p_k,w),\quad
 C_{kk}=J_2(p_k,w).
\]
All other entries of each coefficient vanish. Here the radial scale is
one. The two amplitudes are independent. In the polynomial
\(P(x,y)=D+xA+yB+xyC\), \(x\) multiplies the backward insertion.
Let \(E_J(x,y)=\log|\det P(x,y)/\det D|\).
[`jacobi`](ChargeLimit/GDRatio.lean) proves
\[
 \partial_x\partial_y E_J(0,0)
  =\Re\operatorname{tr}(FC-FAFB),\quad FD=1 .
\]
[`Mixed`](ChargeLimit/GDMixed.lean) requires existence of the inner
derivative for all outer arguments in a neighborhood of zero.
[GDPencil](ChargeLimit/GDPencil.lean) works near determinant one
and uses the real part of the local complex logarithm.

[GDTrace](ChargeLimit/GDTrace.lean) evaluates the trace of the product
of the two opposite transfers. [GDPeriodic](ChargeLimit/GDPeriodic.lean)
proves the phase identity across zone boundaries.
[GDAlias](ChargeLimit/GDAlias.lean) transfers it to both inverses.
Thus the second inverse in the product can be evaluated at \(p_k+w\).
The argument also works at \(d=0\) and when \(\sigma=\sigma^{-1}\).

For the sum over the three colors of \(E_Q/2-E_G\),
[`finite` and `trace_eq`](ChargeLimit/GDTheorem.lean) identify the
mixed derivative with
\[
   \sum_k \mathrm{total}_{ij}(1,h,p_k,2\pi d/N)
\]
in the notation of [GLPrice](ChargeLimit/GLPrice.lean). No factor of
the number of sites is absorbed into this equality. This theorem
computes the determinant of a polynomial matrix with the given
derivatives. [The full background calculation](BACKGROUND.md) proves the same
derivative with the unexpanded Wilson and regulator matrices.
