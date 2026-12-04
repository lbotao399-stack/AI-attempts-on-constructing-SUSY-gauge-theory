# Surface-cost native Wilson refresh in the annealed bridge

Keep the original positive pure-Wilson gauge law as the sampling measure; the oriented Pfaffian and AP source/cofactor remain undivided **final marks**, not terms in the transition law. In the [incomplete-refresh theorem](WARD_NATIVE_ANNEALED_OVERLAP.md), all genuine intermediate pure Wilson laws can be handled at the original \(\beta=4\log N\). The bound here is a deterministic finite-cutoff mixing guarantee exponential in a spatial cross section, not a polynomial mixing claim.

At a given stage work first in the original unfixed cylinder of links, with normalized product Haar \(H\), including the periodic temporal seam. Let \(M=4N^4\) and
\[
 \mu(dU)=Z^{-1}e^{-E(U)}H(dU),\qquad
 E(U)=\sum_p c_p\bigl(1-\tfrac12\operatorname{ReTr}U_p\bigr),\quad 0\le c_p\le\beta .
\]
In particular this covers nonuniform retained- and dropped-plaquette couplings on the forest or tube bridge. A proposal already drawn in temporal forest gauge admits the equivalent unfixed draw by restoring independent Haar orbit coordinates on the corresponding forest, with the unfixed temporal seam retained. Alternatively the resulting bound restricts to the gauge-invariant subspace of \(L^2(\mu)\), because the heat-bath operator commutes with the local gauge action. No extra Faddeev–Popov density appears for tree-edge Haar unfixing, by successive Haar invariance from each root.

## A hybrid-state estimate for compact links

Order the \(M\) links. Let \(\mathcal H_i\) be conditional expectation given all links except \(i\), and \(\mathcal H=M^{-1}\sum_i\mathcal H_i\) the native random-scan one-link heat bath. Let \(B\) be the maximum number of plaquette supports crossing an ordered prefix cut, counting only partial supports, not every face involving a designated link.

For independent \(x,y\) of law \(\mu\) use the hybrid path replacing \(y\)'s entries by \(x\)'s entries in order. Immediately before link \(i\), write
\[
 z=(x_{<i},y_{\ge i}),\quad w=(y_{<i},x_{\ge i}),
 \qquad z'=(z_{\ne i},w_i).
\]
The map \((x,y)\leftrightarrow(z,w)\) is a coordinate permutation preserving \(H\otimes H\). In the density ratio all uncut plaquettes appear once with each old value, hence cancel in pairs. On each cut plaquette the four deficits give a difference bounded by \(4c_p\). Thus
\[
 \mu(dx)\mu(dy)\le e^{4\beta B}\mu(dz)\mu(dw)
\]
in this change of variables. Each single-link conditional density is between \(e^{-12\beta}\) and \(e^{12\beta}\) relative to its coordinate Haar law: at most six plaquettes touch that link, each with deficit range at most two. The same upper bound holds for the unconditional coordinate marginal. Therefore \(\mu_i(dw_i)\le e^{24\beta}\mu(dw_i\mid z_{\ne i})\) for every exterior for which the densities are defined. Integrating out the other coordinates of \(w\) gives
\[
 \int\mu(dx)\mu(dy)|f(z')-f(z)|^2
 \le 2e^{4\beta B+24\beta}
       \langle f,(I-\mathcal H_i)f\rangle_\mu.
\]
The factor of two follows from the conditional variance identity for two independent coordinates given their shared exterior. This argument conducts no discrete point-mass comparison and applies to real or complex \(L^2\) functions on the continuous links.

The path Cauchy bound \(|f(x)-f(y)|^2\le M\sum_i |f(z')-f(z)|^2\) and independent-copy variance now give
\[
 \operatorname{Var}_\mu f \le M^2 e^{4\beta B+24\beta}
                 \langle f,(I-\mathcal H)f\rangle_\mu .
\]
\(\mathcal H\) is a positive selfadjoint average of orthogonal projections, so its centered \(L^2(\mu)\) operator norm is at most \(1-\gamma\) with \(\gamma=M^{-2}e^{-4\beta B-24\beta}\).

## Count the actual temporal cut

Order links by their starting time first; the ordering inside each slice is arbitrary. A partial slice at clock \(t\) can cut spatial faces only in that slice (at most \(3N^3\)). Each temporal plaquette uses link starts in its own base slice and the following slice modulo \(N\), so temporal faces crossing the prefix must have base time \(t-1,t\), or \(N-1\) for the wrap (at most \(9N^3\)). Empty/full slice boundaries obey the same overestimate. Thus \(B\le12N^3\), and for the full hierarchy of actual intermediate laws,
\[
 \gamma\ge(4N^4)^{-2}e^{-48\beta N^3-24\beta}.
\]
One-link refresh is exact: at a fixed exterior its fundamental \(SU(2)\) quaternion density is proportional to the exponential of a linear staple dot product, with the actual local \(c_p\); choose the scalar coordinate along the staple in its radial Haar law and a uniform residual axis. The same update may be interpreted on the gauge quotient, but the proof does not require performing gauge fixing during updates.

For example \(s=\lceil(\log 4)/\gamma\rceil\) such random-link updates per annealing stage give the adjoint centered-density contraction \(r\le1/4\) required by the native AIS overlap bound; \(\mathcal H^s\) leaves each **actual** annealing law invariant. With the earlier stage bound this proves a bona fide finite-cutoff bridge estimate, using a surface-scale exponential cost rather than whole-volume simultaneous refresh. It does not prove a useful polynomial-cost native algorithm or yield a sample of adequate signed marked precision. The actual final moment and signal of an oriented \(G\), especially the original Ward propagated contrast, are still required, and the denominator and independent-history products are unchanged. There is no heavy sign conclusion and no score change.

[Exact periodic cut and hybrid-action replay](check_ward_native_surface_refresh.mjs).