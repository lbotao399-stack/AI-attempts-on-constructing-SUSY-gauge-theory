# Removing electric damping in a clipped equal-slice source state

Use the original signed AP normalization \(Z=\operatorname{Tr}T^N\).
In the native electric frame let \(S\ge0\) be the cyclic thermal
operator, including the physical projection. Put \(X=C_e/\beta\),
\(P_R=1_{\{X>R\}}\), and
\(\omega_{\rm el}(A)=\operatorname{Tr}(S^{1/2}AS^{1/2})/Z\).
The original #53 first-moment law gives uniform integrability of \(X\)
for vanishing real mass, including the near-pole family.

Let \(M\) be a bounded fixed-support electric-frame multiplication/coherent
mark, with uniformly bounded first and second commutators with the scaled
electric generators \(j_a=J_a/\sqrt\beta\). A local magnetic clover with
smooth clipping in all its selected scaled plaquette coordinates, times
its local bounded canonical Majorana field, has these bounds by the
chain rule. This is a local source in the electric frame, not a
spatial-frame insertion transported through the polar isometry.

The actual source-state tail obeys
\[
 \frac{\|X^{1/2}P_R M S^{1/2}\|_2^2}{Z}
 \le C_M\left[\omega_{\rm el}((1+X)P_L)+\frac{(1+L)^2}{R}\right],
 \qquad R,L\ge1 .
\]
Split the input at \(P_L\). On the high subspace use the first-order
product rule in \(\sum_a\|j_a Mv\|^2\). On the low subspace use
\[
 XM=MX+2\sum_a[j_a,M]j_a+\sum_a[j_a,[j_a,M]],
 \qquad X=\sum_a j_a^2 ,
\]
to bound \(\|XM(1-P_L)\|\le C_M(1+L)\). The output projection satisfies
\(\|X^{1/2}P_R w\|\le R^{-1/2}\|Xw\|\). Taking Hilbert–Schmidt norms
requires no commutation of \(P_L\) with \(S\). Taking \(L=R^{1/4}\)
proves uniform integrability at the original \(Z\) in the actual source
state \(M S M^\dagger/Z\).

The unweighted ordered quadratic electric forms, including the bounded
scalar contact of the joined insertion, are dominated by \(C(1+X)\).
For two links use \(C(1+X_e+X_{e'})\), with both marginals controlled as
above. Polarization or Cauchy–Schwarz gives mixed pairs of such source
marks. On compact scaled spins the bounded kinetic damping factor tends
uniformly to one as its parameter goes to zero after the cutoff limit;
the displayed tail bound controls its complement. This removes the
electric damping for the quadratic forms in this specific source state,
without assuming a raw fourth moment. A corresponding relative statement
after division by the source norm requires an independent floor.
Magnetic clipping, intervening time evolution, and the complete
unweighted double-supervariation are not covered. No ledger change.
