# Original AP electric-spin tails at the kinetic half collar

Use the original Gauss-invariant Wilson–Majorana antiperiodic transfer on a periodic spatial side \(N\) with \(V=N^3\), \(\beta=4\log N\), and the original mass cap. Use the two canonical realizations \(T=MKM\) and \(X=K^{1/2}M^2K^{1/2}\), where \(M=(vF_m)^{1/2}\), \(v=\exp(-\beta E_s)\) and \(F_m\) is the native positive Fock factor. The native bounds \(e^{-CV}I\le F_m\le e^{CV}I\) follow from the uniform spatial Fock factorization on this cap. Normalize each positive Wilson kinetic convolution by its constant eigenvalue, so its degree-\(\ell\) eigenvalue (spin \(\ell/2\)) is
\[
 k_\ell=I_{\ell+1}(\beta)/I_1(\beta),\qquad
 h_\ell=-\log k_\ell,\qquad
 H_K=\sum_e h_e.
\]
This only rescales \(Z=\operatorname{Tr}_{\rm phys} X^N=\operatorname{Tr}_{\rm phys} T^N\). No positivity of the fieldwise Pfaffian is used.

## A pressure trial at the geometric gauge scale

The kinetic centered pressure probe
\[
 Z(t)=\operatorname{Tr}_{\rm phys}(K^{t/2}M^2K^{t/2})^N
\]
has convex logarithm by Schatten three-lines on \(M K^{t/2}\), and its derivative at \(t=1\) is \(-N\omega_X(H_K)\). This derivative uses the normalized \(X\)-state, not multiplication on the factor-centered slice. Thus
\[
 \omega_X(H_K)\le \tfrac2N(\log Z(1/2)-\log Z(1)).
\]
The numerator endpoint obeys \(\log Z(1/2)\le C N V+C V\log(1+\beta)\). Indeed \(M^2\le e^{CV}I\) bounds each eigenvalue of \(K^{1/4} M^2 K^{1/4}\) by the corresponding eigenvalue of \(e^{CV}K^{1/2}\) on the physical space; the unrestricted kinetic trace is at most \(2^{6V}[\sum_\ell (\ell+1)^2 k_\ell^{N/2}]^{3V}\), with the sum \(O((1+\beta)^3)\) by the Wilson factorial tail.

For the lower endpoint use the gauge-saturated small-ball Rayleigh trial of [the independent spatial resolvent proof](../majorana_elimination/physical_spatial_resolvent.md), but in the constant-eigenvalue-one convention. Let \(S\) be the spatial gauge saturation of the set where every link is within quaternion angle \(\beta^{-1/2}\) of identity, and \(\Omega\) the gauge-invariant Fock vacuum. Then \(E_s\le CV/\beta\) on \(S\), and \(\psi=M^{-1}1_S\Omega\) lies in the Gauss space with \(\|\psi\|^2\le e^{CV}|S|\). For each \(U\in S\), some gauge translate of the product ball contains \(U\). For all \(U'\) in that translate the angular distance on each link is at most \(2\beta^{-1/2}\). The normalized one-link kernel is there at least \(c\beta^{3/2}\); the volume of each link ball is at least \(c'\beta^{-3/2}\). Integrating first over this translate and then over \(U\in S\) gives \(\langle\psi,T\psi\rangle=\langle1_S\Omega,K1_S\Omega\rangle\ge e^{-CV}|S|\). The choice of translate for each \(U\) is used only for a uniform bound on its inner integral. Consequently \(\log Z(1)\ge -CNV\). The same transfer remains in both estimates. Combining them yields
\[
 \boxed{\omega_X(H_K)\le CV.}
\]
In a translation-invariant torus the link directions can be bounded separately: each link in one direction has the same nonnegative mean, hence \(\omega_X(h_e)\le C\). This is stronger than the earlier \(O(\beta V)\) first kinetic-energy estimate.

## Polynomial half-collar tail, exactly on the external states

The positive Bessel recurrence and order monotonicity give
\(I_n/I_{n+2}\ge 1+2(n+1)/\beta\).
Multiply these inequalities along the index chain of every second degree; for odd degree \(I_1/I_2\ge1\). The final fixed fraction of the chain has \(n+1\gtrsim\ell\), so
\[
 h_\ell \ge c\ell\log(1+\ell/\beta)\ge c'\min(\ell^2/\beta,\ell)
 \qquad(\ell\ge2).
\]
For any fixed set \(S_0\) of spatial links define \(Q_J\) as the joint-cut complement, that at least one link has degree \(>J\). The actual original \(X\)-state satisfies
\[
 \omega_X(Q_J)\le C|S_0|\frac{\beta}{J^2},
 \qquad 2\le J\le\beta .
\]
This needs neither independent links nor a kinetic proxy state.

The polar unitary \(U\) of \(MK^{1/2}\) is unitary on the physical space: both \(MK^{1/2}\) and its adjoint have zero kernel and dense range. It intertwines \(T=UXU^*\) and \(K^{1/2} M=U^* T^{1/2}\). In particular
\[
 \frac{\|Q_J K^{1/2}M T^{(N-1)/2}\|_2^2}{Z}
 =\omega_X(Q_J).
\]
Here the norm is Hilbert–Schmidt, not an operator norm. More generally if \(0<a\le N/2\), \(p=N/a\), Schatten Araki–Lieb–Thirring gives
\[
 Z^{-1/p}\|Q_J U^*T^a\|_p\le\omega_X(Q_J)^{1/p}.
\]
When \(a\ge1/2\) the operator in the norm is literally \(Q_J K^{1/2}M T^{a-1/2}\); this is the actual multiplier-weighted half collar on that arc. A uniformly bounded finite Peter–Weyl-band multiplication \(C\) inserted **after** the collar, shifting degrees on these links by at most \(d\), has \(Q_J C(1-Q_{J-d})=0\). The same estimate for \(Q_J C U^*T^a\) follows with \(\|C\|\omega_X(Q_{J-d})^{1/p}\). For fixed support \(S_0\), \(J=\lfloor\beta^{3/4}\rfloor\) makes the half-collar Hilbert–Schmidt tail \(O(\beta^{-1/4})\) and the original low or crossing relative commutator \(O(\beta^{-1/4})\) from [the finite-cut estimate](NATIVE_KINETIC_OCCUPATION_RELATIVE_CUT.md). It does not bound arbitrary electric current vectors before the collar. Uniformly bounded marks are essential in this argument.

## A one-link exception: the whole relative kinetic defect is small at midpoint

Suppose \(C\) is a bounded gauge-equivariant multiplication with precisely one active link \(e\), integer Peter–Weyl degree at most adjoint, and any fixed local Fock matrix. Spectator spins are unchanged, and the only nonzero changed-degree blocks have \(\ell\mapsto\ell\pm2\). For \(n=\ell+1\),
\[
 1\le r=I_n/I_{n+2}\le
 1+2(n+1)/\beta+4(n+1)(n+2)/\beta^2.
\]
If \(\ell\le\beta\), the relative factor \(r^{1/2}-r^{-1/2}\le r-1\) is \(O((1+\ell)/\beta)\); for \(\ell\ge\beta\) use \(\sqrt r\le C(1+\ell)/\beta\) from the same bound. The smaller-degree \(\ell\) therefore controls both orientations, including arbitrarily high spins. In all ranges
\[
 \frac{\ell+1}{\beta}
  \le C\beta^{-1/2}(1+h_\ell).
\]
For low degrees this follows from \(1+\ell/\sqrt\beta\lesssim1+\ell^2/\beta\); for high degrees use \(h_\ell\gtrsim\ell\). With \(G_e=1+h_e\), the original relative defect has on its spectral form core the factorization
\[
 R_C=K^{-1/2}[K,C]K^{-1/2}=G_e^{1/2}D_CG_e^{1/2},\qquad
 \|D_C\|\le C\beta^{-1/2}\|C\|.
\]
Indeed each shift is a direct sum of orthogonal input and output blocks of \(C\), rescaled by its relative factor divided by \((G_e(\ell)G_e(\ell+2))^{1/2}\). The same-degree blocks of the commutator are zero and all spectator eigenvalues cancel. This is a form estimate, not a claim that \(R_C\) is bounded. The form extends to the exact midpoint trace by thermal Cauchy–Schwarz (equivalently its trace-class sandwich):
\[
 \frac{\|T^{(N-1)/2}M[K,C]M T^{(N-1)/2}\|_1}{Z}
 =\frac{\|X^{N/2}R_C X^{N/2}\|_1}{Z}
 \le \|D_C\|\omega_X(G_e)
 \le C\beta^{-1/2}\|C\|.
\]
Polar intertwining proves the equality first on cores and then by the bounded physical left side and the trace-class form on the right. This is an actual normalized midpoint estimate for the kinetic part. An adjoint link-dependent projection mixing the one-particle sectors on two adjacent sites, with other pair-sector components zero, is an example of a gauge-equivariant single-link mark. No identification of this dimer projection with the true Wilson hard-particle grading follows.

For multi-link marks with coincident nonzero spin shifts, products of the relative factors can grow as powers of the high degrees. The first pressure moment does not control the necessary mixed moments and the small tail above cannot be used to discard unbounded high–high terms. The midpoint estimate does not transfer by itself to unequal original Ward arcs or to unbounded electric readers. In the full \([C,T]\), both spatial-multiplier commutators remain; a small normalized kinetic contribution is not a physical occupation or Ward gate. No score change.
