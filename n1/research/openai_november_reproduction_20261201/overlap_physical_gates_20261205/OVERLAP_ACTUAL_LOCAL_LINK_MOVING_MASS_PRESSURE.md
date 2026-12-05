# Actual fixed-exterior moving micro-mass law: Krylov rank for local link changes

This controls a genuine **conditional moving gauge law** on its prescribed positive-mass interval with the same original AP overlap, Wilson/collar factor and terminal Pfaffian. Exteriors are fixed in the comparison, not drawn from an unchanged approximate measure. It requires no near-flat condition on the exterior and no ambient low spectral moment. It does not control the moving distribution of exteriors, and does not itself certify a signed physical anchor.

Let \(U,U'\) be two actual admitted gauge fields in the same link frame, differing at at most \(k\) links. Write \(H_U,H_{U'}\) for their Hermitian Wilson donors with the original AP seam, \(D_U,D_{U'}\) for the actual canonical half overlap, \(V=N^4\), and \(T_m(U)\) for the actual oriented positive shifted terminal top, at physical mass \(m\) with \(D_m=(1-m)D+mI\). The original terminal \(Q(U)\) can change with the gauge field, with rank \(\le r\) uniformly; keep it and its actual contact fixed on each history while varying \(m\). Work with \(m\in[c_-N^{-2},c_+N^{-2}]\) at large \(N\), strict physical support with the uniform Wilson donor gap, and \(\|Q\|\le1\).

## A global algebraic rank, not the volume of a neighborhood box

For nearest-neighbor Wilson hopping, changing \(k\) links changes only the corresponding endpoint blocks, so \(\operatorname{rank}(H_U-H_{U'})\le Ck\) (including untouched AP seam signs). There is a common real odd polynomial \(P_\ell\) of degree \(O(\ell)\) approximating \(\operatorname{sgn}(H)\) with operator error \(Cq^\ell\), \(q<1\), uniformly for either donor over the actual collar; use the bounded binomial series for \(H(H^2)^{-1/2}\) on the common squared spectrum \([\gamma^2,M^2]\). The algebraic telescope
\[
 H_U^n-H_{U'}^n=\sum_{j=0}^{n-1} H_U^j(H_U-H_{U'})H_{U'}^{n-1-j}
\]
puts the entire difference \(P_\ell(H_U)-P_\ell(H_{U'})\) in a single Krylov span \(\sum_{0\le j<\deg P_\ell}H_U^j\operatorname{ran}(H_U-H_{U'})\) of dimension \(O(k\ell)\). Multiplication by the fixed \(\Gamma/2\) in \(D\) does not change rank. Thus \(D_U-D_{U'}=F+E\) with \(\operatorname{rank}F\le Ck\ell,\ \|E\|\le Cq^\ell\). There is no statement that the exact overlap difference has finite rank, nor any assumption that the individual eigenvectors are local.

The dimensionless bare log-mass score on the true physical history is \(\sum_j f_m(\sigma_j(D))\), where
\[
 f_m(s)=\frac{m^2(1-s^2)}{2[m^2+(1-m^2)s^2]},\qquad 0\le s\le1 .
\]
Use the monotone extension by 0 for \(s>1\). Its range is \([0,1/2]\), and on \([0,1]\) its slope is \(-m^2s/[m^2+(1-m^2)s^2]^2\), bounded in magnitude by \(C/m\) for \(m\le1/2\). Compare \(D_U\) with \(D_U-E\) by singular-value Lipschitz, then \(D_U-E\) with \(D_{U'}\) by the rank inequality for singular counting functions: changing a matrix by rank \(d\) changes the number of singular values below any threshold by at most \(d\), by restricting the min-max subspaces to the kernel of the change. Integrating the monotone test (whose total variation is \(1/2\)) gives actual bare log-mass score difference \(\le C(k\ell+Vq^\ell/m)\). The intermediate matrix need not be a genuine overlap and is used only for this deterministic spectral comparison, never for measuring gauge fields. Each true terminal shift contributes at most \(r/2\) to \(|m\partial_m\log T_m-m\partial_m\log p_m|\) by the exact previous compatible rank pressure identity. Thus taking \(\ell=C_0\log N\) with \(N^6q^\ell\le N^{-2}\) gives
\[
 \left|m\partial_m\log T_m(U)-m\partial_m\log T_m(U')\right|
 \le C(k\log N+r+N^{-2}) .
\]
Importantly, there is no contribution proportional to \(V\) multiplying the actual log mass step after this local-history comparison.

## Conditional moving top law and literal absolute source

Fix every link outside a specified set of \(k\) links and compare the actual conditional laws, denoted \(\nu_a^e,\nu_b^e\), at two positive physical masses \(a,b\) in the same range. The exterior is \(e\). Whenever the conditional admitted domain has positive weight, both laws have the same original Wilson/collar support and a positive density there. No Markov or independence assumption is made about that domain. The raw mass likelihood \(T_b(U)/T_a(U)\) on it has log oscillation at most
\[
 \omega=C|\log(b/a)|(k\log N+r+N^{-2})
\]
by integrating the field-to-field score bound. Denote the normalized likelihood by \(L=d\nu_b^e/d\nu_a^e\). Its mean is 1, it lies in \([e^{-\omega},e^\omega]\), and its essential extremal ratio is at most \(e^\omega\). If two positive bounds \(l,u\) enclose \(L\) and \(l\le1\le u\), convex extremization with mean 1 gives TV at most \((u-1)(1-l)/(u-l)\) and variance \(\le(u-1)(1-l)\). Optimizing under \(u/l\le e^\omega\) gives
\[
 d_{\rm TV}(\nu_b^e,\nu_a^e)\le\tanh(\omega/4),\qquad
 \chi^2(\nu_b^e\|\nu_a^e)\le\sinh^2(\omega/2).
\]
For bounded \(k,r\) this is actual conditional convergence for \(|\log(b/a)|=o(1/\log N)\), uniformly in all genuine fixed exteriors with nonzero mass.

Set \(J_m=n_m/T_m\) in the original literal source units, with both ordered AP arcs and original contacts retained; \(H_a^e=\nu_a^e(|J_a|)>0\). A useful local advantage over the ambient chi-square test is that the bounded likelihood needs only a **relative \(L^1\) cofactor drift**, not an \(L^2\) anchor of the mark itself. In fact the full variation norm between the two unnormalized signed measures \(J_m\nu_m^e\) is bounded by
\[
 E_e=e^\omega\,\nu_a^e(|J_b-J_a|)+(e^\omega-1) H_a^e .
\]
The same inequality holds for the two unnormalized absolute measures by the modulus inequality. It gives TV of the two actual conditional normalized \(|n|\) laws at most \(E_e/H_a^e\), and difference of their original signed phase ratios at most \(2E_e/H_a^e\), when the \(b\) absolute normalization exists. The pointwise fixed-positive-mass marked contraction estimate supplies one route to the first term, but no uniform relative source bound is claimed here. Nor can the uniform conditional result be integrated against an unchanged exterior marginal unless that actual exterior comparison is available separately. No higher score or full gate is implied.
