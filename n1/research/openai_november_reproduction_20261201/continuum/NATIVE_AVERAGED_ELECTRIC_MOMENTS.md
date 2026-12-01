# Native averaged electric moments and unfiltered unequal arcs

Let \(V=N^3\), \(K=e^{-H_K}\) be the normalized Wilson electric convolution, and \(X=K^{1/2}M^2K^{1/2}\) the original kinetic-centered positive canonical AP transfer on the physical Gauss space. Write \(Z(q)=\operatorname{Tr}_{\rm phys}X^q\), \(Z=Z(N)\), and \(\omega(B)=Z^{-1}\operatorname{Tr}_{\rm phys} X^N B\). Take the original mass cap and \(\beta=4\log N\). Use [the kinetic collar convention](NATIVE_KINETIC_COLLAR_SPIN_TAIL.md); this is not a positive reweighting of the path integral.

## A genuine exponential moment

The physical polar relation \(MK^{1/2}=UX^{1/2}\) implies \(K^{-1/2}X^{1/2}=MU\) with a bounded right-hand side. Consequently
\[
 \operatorname{Tr}X^{N/2}e^{H_K}X^{N/2}
 =\|MU X^{(N-1)/2}\|_2^2
 \le \|M\|^2 Z(N-1).
\]
The equality of closed form traces can be read with increasing spectral cutoffs of \(H_K\).

The small-ball Gauss Rayleigh trial gives \(\lambda_{\max}(X)\ge e^{-CV}\). The upper canonical bound \(M^2\le e^{CV}I\) gives \(X\le e^{CV}K\); min–max and the Wilson electric spin trace give \(\log Z(N/2)\le C N V\). Here \(\operatorname{Tr}K^{N/2}\) is at most the product of polynomial-in-\(\beta\) one-link sums and the finite Fock dimension, as in the preceding note. Also \(Z(N)\ge\lambda_{\max}(X)^N\ge e^{-CNV}\). Log-convexity in \(q\) now gives
\[
 \log Z(N-1)-\log Z(N)
 \le \frac2N\big(\log Z(N/2)-\log Z(N)\big)\le CV .
\]
These are powers of the *same* transfer, not two different physical AP periods. We conclude
\[
 \omega(e^{H_K})\le e^{CV},\qquad
 \omega(\mathbf 1_{\{H_K/V>C+s\}})\le e^{-sV}\quad(s>0).
\]
All fixed moments of \(H_K/V\) are uniformly bounded. For each fixed \(s>0\), its exponential moment is uniformly bounded by Jensen for \(V\ge s\). This proves mixed kinetic bounds for independently uniformly averaged link positions, not for a chosen adjacent link tuple. For example \(F_e=(1+\ell_e)/\beta\) satisfies \(F_e\le C\beta^{-1/2}(1+h_e)\) by the Bessel lower bound in the preceding note, giving the corresponding \(\beta^{-1/2}\) scale for every fixed moment of its spatial average.

## Unfiltered, normalized averages of one-link defects

For each \(e\) in a set \(I\) of \(\# I\ge cV\) links, let \(C_e\) be a bounded gauge-equivariant multiplication mark, with Peter–Weyl content consisting only of spin zero and adjoint on that link, as in the preceding note. Its Fock part can be any bounded matrix allowed there. Put \(R_e=K^{-1/2}[K,C_e]K^{-1/2}\) and \(R_I=(\# I)^{-1}\sum_{e\in I}R_e\). Use the original form bound \(R_e=G_e^{1/2}D_eG_e^{1/2}\), \(G_e=1+h_e\), \(\|D_e\|\le C\beta^{-1/2}\|C_e\|\). Applying Cauchy–Schwarz to the two direct-sum sequences \((G_e^{1/2}v)_e\), \((G_e^{1/2}w)_e\) gives
\[
 R_I=G_I^{1/2}D_IG_I^{1/2},\qquad
 G_I=\frac1{\# I}\sum_{e\in I}G_e,\qquad
 \|D_I\|\le C\beta^{-1/2}\sup_{e\in I}\|C_e\|.
\]
All fixed moments of \(G_I\) are bounded because \(G_I\le1+H_K/(cV)\) with commuting electric generators. The \(D_e\) need not commute with \(G_e\).

Take any macroscopic AP arcs \(a+b=N\), \(a,b\ge\delta N\) with fixed \(\delta>0\), and write \(m=\min(a,b)\), \(p=N/m\). When \(a\le b\), split \(X^b=X^mX^{b-m}\) and use Schatten Hölder with exponents \(p,p,N/(b-m)\) (omit the last factor at midpoint). Araki–Lieb–Thirring at exponent \(p/2\ge1\) gives \(\|X^mG_I^{1/2}\|_p^p\le\operatorname{Tr}X^{mp}G_I^{p/2}\) and likewise for its adjoint. Therefore
\[
 Z^{-1}\|X^aR_I X^b\|_1
 \le \|D_I\|\,\omega(G_I^{p/2})^{2/p}
 \le C_{\delta,c}\beta^{-1/2}\sup_{e\in I}\|C_e\|.
\]
The \(b\le a\) case is symmetric. Bounded spectral truncations of \(G_I\) converge in the indicated Schatten factors, using the same trace inequality and the finite \(p/2\) moment. Via the original polar map this is the normalized true trace pairing of \((\# I)^{-1}\sum_e M[K,C_e]M\) between \(T^{a-1/2}\), \(T^{b-1/2}\) with any bounded reader, with no reader gap filter. For a translation-invariant reader and covariantly translated one-link marks, any one link's scalar pairing equals its orbit-averaged pairing (use seam-compensated translations if needed).

These unfiltered bounds do not cover a coherently \(V^{-1/2}\)-normalized sum, multiple simultaneous relative shifts within a single defect, or the outer spatial-multiplier commutators. The physical Ward lower margin, sign, and score remain open.

## Coherent low-spin truncation for local odd marks

There is also a stronger estimate for the coherently \(V^{-1/2}\)-normalized sum *after* a one-link spin truncation. Suppose \(C_e\) is odd and Fock-local in a uniformly bounded neighborhood of \(e\), with uniformly bounded incidence number for overlapping neighborhoods. Let \(P_e\) be the electric spin cut \(\ell_e\le J\) for \(J\le\beta\), and \(L_e=P_eR_eP_e\). The one-link angular bound and spin-zero/adjoint shifts in the collar estimate give on both orientations
\[
 \|L_ev\|^2+\|L_e^\dagger v\|^2
 \le C\beta^{-1}\sup_f\|C_f\|^2\langle v,G_ev\rangle .
\]
Indeed the relative angular factor for low input \(\ell\) and output \(\ell\pm2\) is bounded by \(C(1+\ell)/\beta\); inside this cutoff, \((1+\ell)^2/\beta^2\le C(1+h_\ell)/\beta\) by the quadratic part of the Bessel lower bound. The finitely many shift components are orthogonal within each shift, and one uses finite Cauchy–Schwarz between the shifts.

The odd \(L_e\) and its adjoint anticommute with odd \(L_f\) and its adjoint on disjoint fermion neighborhoods. This identity holds already before Gauss restriction: the single-link spectral and multiplication factors and any accompanying gauge multiplication factors on spectator links commute with the other distinct one-link defect if its active link is not among those spectator factors. Assume this latter link-disjointness condition too, by counting any such overlapping gauge supports among the uniformly bounded incidence neighborhoods. The one-link inputs remain fixed spectators in the polar form. For \(S=V^{-1/2}\sum_e L_e\), expand \(S^\dagger S+SS^\dagger\); all disjoint terms vanish and every overlapping term is bounded by sums of local squared norms via Cauchy–Schwarz. Thus \(S^\dagger S\le C\beta^{-1}\sup_e\|C_e\|^2(1+H_K/V)\) as forms. In particular \(S=D(1+H_K/V)^{1/2}\) for bounded \(D\) of norm \(O(\beta^{-1/2}\sup_e\|C_e\|)\). Apply the same Schatten splitting and ALT as above, now with only one weighted factor, to obtain \(Z^{-1}\|X^a S X^b\|_1=O_\delta(\beta^{-1/2}\sup_e\|C_e\|)\) on macroscopic arcs. This statement does not bound the discarded high-spin part of the coherent defect. A first local kinetic energy moment does not justify replacing the \(L_e\) by the unbounded \(R_e\) in the sum-of-squares bound.
