# Outward native Pfaffian curvature certificate on the N36 pair

The [finite charged calculation](RG_POLARIZED_PAIR_NATIVE_PF_N36_HEAVY_NUMERICAL.md) at \(m=-1/2\) and the original AP mesh has now been enclosed. This is the same reflected nonaligned pair, not the positive-heavy hopping expansion. The two log-Pfaffian gradient components vanish exactly by the exterior reflection. The signed Pfaffian ratio is the determinant of one charged 64-dimensional projected block, not a square root.

Replayed the projected AP inverse using fixed-point integer trigonometry at scale \(10^{70}\): \(\pi=16\arctan(1/5)-4\arctan(1/239)\) with 100 terms and a 45-term Taylor enclosure on the reduced \([-\pi,\pi]\) interval. Use the exact lower bound \(1/4\) on the free Wilson squared denominator. The conservative trig, denominator, and reciprocal bounds are \(2\cdot10^{-15},3\cdot10^{-13},5.1\cdot10^{-12}\); the AP time sums are enclosed with error \(<2.5\cdot10^{-10}\). Summing the \(36^3\) spatial terms with the finite-length rounding bound gives \(<10^{-8}\) error per real and imaginary entry of \(K\), hence \(\|K-\widehat K\|_\infty<10^{-6}\) and \(\|M-\widehat M\|_\infty<2.1\cdot10^{-6}\), for \(M=I+K\Delta\).

A computed inverse had midpoint residual \(1.13\cdot10^{-15}\); the induced outward residual is \(<4.5\cdot10^{-6}\). Neumann residual bounds give \(\|G_{\rm loc}-\widehat G_{\rm loc}\|_\infty<1.2\cdot10^{-5}\). Retaining both ordered link derivative factors and the trace rounding gives \(<.0063\) error about \(H_{st}=.04608272229\) at the midpoint. For the sign use separate pivoted LU (midpoint reconstruction residual \(3.06\cdot10^{-16}\)): its exact dyadic reconstruction differs from \(M\) by less than \(2.2\cdot10^{-6}\), with inverse norm below \(2.02\). The determinant ratio to the dyadic reconstruction differs from one by \(<(1+4.5\cdot10^{-6})^{64}-1<.0003\); the exact charged determinant is real, so the resulting sign is unambiguous.

The complete bounds are
\[
 H_{st}\in[.0397,.0525],\qquad
 \operatorname{Pf}/\operatorname{Pf}_{\rm flat}\in[.23090,.23109],\qquad
 259/8712+H_{st}/12\in[.0330,.0342].
\]
The finite exterior includes all charged Pfaffian terms and the exact vanishing gradient terms. It supplies a genuine heavy fixed-exterior polarized coefficient, not the ambient gauge-integrated sign or a new score.
