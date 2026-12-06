# Native C2 reduces to a literal on-site chiral clover

Use the exact AP Wilson shifts \(T_i\), \(d_i=(T_i-T_i^\dagger)/2\), \(a_i=I-T_i\), \(L=\sum_i a_i^\dagger a_i/2\) of B085_NATIVE_ONE_GAMMA_WARD_GRADIENT_ABSORPTION_0842.md. Keep the original \(C_2=-\sum_{i<j}\gamma_i\gamma_j[d_i,d_j]\), the literal dressed reader \(Y=J\chi_e\Omega^{1/2}\) and the same gauge/marked \(Ww/Z_A\). This result does not remove the unknown signed physical spin curvature; it replaces its transported contractions by exactly one local clover and absorbs all transport errors.

For \(A=T_i^\epsilon\), \(B=T_j^\delta\) with \(\epsilon,\delta=\pm1\), set \(P=ABA^\dagger B^\dagger\), \(W=BA\), \(K=(P-P^\dagger)/2\), and \(R=(P+P^\dagger)/2-I\). These are true oriented based plaquettes and the two-hop transporter, not Taylor truncations. In particular \(P-I=K+R\) and \(R=-(P-I)^\dagger(P-I)/2\). Denote these by \(P_{ij}^{\epsilon\delta}, W_{ij}^{\epsilon\delta}, K_{ij}^{\epsilon\delta}, R_{ij}^{\epsilon\delta}\). The four-corner clover in the actual adjoint representation is the site diagonal anti-Hermitian multiplier
\[
 F_{ij}=\tfrac14\sum_{\epsilon,\delta}\epsilon\delta\,K_{ij}^{\epsilon\delta}.
\]
All AP factors remain in \(T_i\), \(W\) and the directional gradients below. The contractible based plaquette \(P\) is AP-sign free, since the two oriented paths have the same temporal sign. Suppressing only the indices on steps, \([A,B]=(P-I)W\) and \(W^\dagger P W=A^\dagger B^\dagger A B=P_{ij}^{-\epsilon,-\delta}\). In particular the opposite-corner weight \(\epsilon\delta\) is unchanged.

## Exact transport separation with a quantitative kinetic absorption

Put \(\gamma_{ij}=\gamma_i\gamma_j\). The operator \(H=\gamma_{ij}K\) is Hermitian, since both factors are skew and act on different indices. For any \(Y\), real polarization gives the exact relation
\[
 2\operatorname{Re}\langle Y,H W Y\rangle_{\rm HS}
 =\langle Y,H Y\rangle_{\rm HS}
 +\langle Y,W^\dagger H W Y\rangle_{\rm HS}
 -\langle (I-W)Y,H(I-W)Y\rangle_{\rm HS}.
\]
Under the full four-corner sum the first two terms each give precisely the same signed clover. Hence
\[
\begin{aligned}
 \operatorname{Tr}(C_2YY^\dagger)
 &= -\sum_{i<j}\langle Y,\gamma_{ij}F_{ij}Y\rangle_{\rm HS}
   +\tfrac18\sum_{i<j,\epsilon,\delta}\epsilon\delta\,
          \langle (I-W)Y,\gamma_{ij}K(I-W)Y\rangle_{\rm HS}\\
 &\quad-\tfrac14\sum_{i<j,\epsilon,\delta}\epsilon\delta\,
          \operatorname{Re}\langle Y,\gamma_{ij}R W Y\rangle_{\rm HS}.
\end{aligned}
\]
The first term is the true clover coefficient at **the same** site/spin/color source \(YY^\dagger\). In the symmetric part of the transport both endpoints are priced by the same native \(U_{\exp}^2\) of the graph-norm estimates: \(R\) is quadratic in the literal chord and \(W\) shifts two edges and is unitary. Pointwise Cauchy--Schwarz on the two endpoint row norms thus bounds the symmetric part by \(C\operatorname{Tr}(U_{\exp}^2\chi_e\Omega\chi_e)\), using the uniformly exponential locality of \(J\). No linkage of different gauge histories occurs here.

Set \(\omega=\max_p\|I-\operatorname{Ad}U_p\|\). Then \(\|K\|\le\omega\) and \(\|(I-W)Y\|_2^2\le2(\|a_iY\|_2^2+\|a_jY\|_2^2)\) by two-hop telescoping and \(\|(I-T_i^{-1})Y\|=\|(I-T_i)Y\|\). In four dimensions each direction lies in three planes; the second term is therefore bounded in modulus by \(6\omega\operatorname{Tr}(LYY^\dagger)\). The original fundamental cap yields \(\omega<1/60\); and \(\|J\|\le1\) from the exact polar/GW formula. With \(U=\chi_e\Omega^{1/2}\), write \(a_iJU=Ja_iU+[a_i,J]U\). The actual graph-norm commutator bound and \(\|a_iJU\|_2^2\le2\|a_iU\|_2^2+2\|[a_i,J]U\|_2^2\) bound the gradient error by \(\tfrac15\operatorname{Tr}(L\chi_e\Omega\chi_e)+C\operatorname{Tr}(U_{\exp}^2\chi_e\Omega\chi_e)\). This numeric fraction is universal on the stated original cap, not a small-curvature assumption on an estimating field. Combined with the previous scalar and \(C_1\) absorptions at, for example, kinetic fractions \(1/8\) each, it leaves strict positive kinetic capacity. The coefficient of the true signed local term does not change.

The \(C_2\) part of the original right-hand Ward obstruction \(X_{e,2}=-\operatorname{Tr}(C_2YY^\dagger)\) may thus be replaced by \(X_{e,\mathrm{cl}}=+\sum_{i<j}\langle Y,\gamma_{ij}F_{ij}Y\rangle_{\rm HS}\) and the controlled expenses just proved. The exact sign of \(X_{e,\mathrm{cl}}\) is kept through the original integration. Taking a modulus of that scalar **after** its original normalized average is not an integration of moduli of individual geometric links.

## Chiral selection and what remains

With \(\Gamma=\gamma_0\gamma_1\gamma_2\gamma_3\) and \(Y_\sigma=(1+\sigma\Gamma)Y/2\), the exact unresolved term is
\[
 X_{e,\mathrm{cl}}
 =\sum_{\sigma=\pm1}\langle Y_\sigma,
   [\,\gamma_{01}(F_{01}-\sigma F_{23})
       +\gamma_{02}(F_{02}+\sigma F_{13})
       +\gamma_{03}(F_{03}-\sigma F_{12})\,]Y_\sigma\rangle_{\rm HS}.
\]
This follows from \(\gamma_{01}\Gamma=-\gamma_{23}\), \(\gamma_{02}\Gamma=\gamma_{13}\), and \(\gamma_{03}\Gamma=-\gamma_{12}\) and is pointwise in the actual gauge history. It neither assumes the contacted source commutes with chirality nor substitutes an uncontacted eigenbasis. For instance if the actual \(F\) were self-dual with this orientation, its \(\sigma=+1\) local term would vanish **even for arbitrary spin polarization in that component**. A native curvature imbalance may therefore be estimated against the appropriate actual source chirality, not by deleting both chiral sectors or taking the spin trace before contraction. No premise makes the real physical ensemble self-dual or controls this remaining local signed form or its linked curvature-square pressure. No gate, renormalized mass, or score is claimed.

Companion: 671,208 exact modular checks of the two-hop AP shift commutator, opposite-corner identity, transport polarization, symmetric plaquette square and four-dimensional chiral signs. These algebra checks do not substitute finite fixtures for the physical source law.
