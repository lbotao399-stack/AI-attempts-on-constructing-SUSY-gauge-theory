# Quantitative unpadded current witness and a Wilson-weight inverse-form obstruction

For the [native finite-cutoff link commutator](WARD_NATIVE_CURRENT_NONZERO_BY_LINK_COMMUTATOR.md), the plaquette pin \(w\) is bounded below on a fixed positive Haar event of its four links; nothing requires the exterior to be flat. Under the normalized spatial Wilson \(v\) law, conditional on the exterior those four links cost at most \(e^{-C\beta}\) times their product Haar event, since only finitely many spatial plaquettes meet them. At spatial volume \(V=N^3\), the spatial Wilson matrix is bounded positive for \(m=-1/2\), and \(\|F^{\pm1}\|\le e^{CV}\) by its bounded single-particle spectrum and local pairing sum. Thus the exact unpadded commutator witness satisfies
\[
 \int v\|G\zeta\|^2\ge e^{-C(V+\beta)}\int v.
\]
Its finite Peter–Weyl trial degrees are uniformly bounded per link: in the finite coherent-spin coefficient each physical link appears only in boundedly many endpoint Grassmann generators, hence only boundedly many factors can survive. The normalized one-step kinetic eigenvalue at fixed spin is \(1+O(1/\beta)\), so kinetic deconvolution on these trials costs at most \(e^{CV/\beta}\). Neither fact handles \(A^{-1/2}\).

An exact comparator rules out a generic argument based on analytic regularity after \(A^{-1/2}\). In a single **pure gauge** spatial plaquette model \(v=e^{a\operatorname{ReTr}(P)/2}\), \(T=v^{1/2}Kv^{1/2}\), take the unpadded constant and normalize \(K1=1\). The deconvolved trial is \(v^{-1/2}\). If it belongs to the inverse-transfer form domain, then \(v^{-1}\) must belong to the \(K^{-1/2}\) domain, because \(\mathrm{ran}\,T^{1/2}=\mathrm{ran}(v^{1/2}K^{1/2})\) by polar decomposition. But
\[
 v^{-1}=\sum_{n\ge0}(-1)^n[I_n(a)-I_{n+2}(a)]\,\chi_{n/2}(P).
\]
Each gauge-invariant plaquette character has norm one in product Haar and spin \(n/2\) on each of four links. The kinetic multiplier is \(\lambda_n^4\), where \(\lambda_n=(I_n(\beta)-I_{n+2}(\beta))/[(n+1)(I_0(\beta)-I_2(\beta))]\). At fixed \(a,\beta>0\), \(I_n(a)-I_{n+2}(a)\sim(a/2)^n/n!\) and \(\lambda_n\asymp(\beta/2)^n/(n+1)!\). Thus terms of the inverse-form norm squared grow factorially and do not tend to zero. Even a finite-degree unpadded constant can fail the inverse-form test solely because of the Wilson weight. This comparator does not show failure for every native trial or rule out quantitative spectral smoothing. It explains why the unpadded overlap does not prove an unequal-arc propagated lower bound.
