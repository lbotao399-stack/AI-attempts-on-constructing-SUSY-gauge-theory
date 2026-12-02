# Complete marked halo coefficients: parity paths and a uniform metric criterion

Let \(S\) be a finite skew matrix on an ordered direct sum of clusters (including the literal ordered external rows in the bordered source matrix). Write \(A_i=S_{ii}\), \(B_{ij}=S_{ij}\). For each edge let \(\sigma_{e,r}\) be its singular values, and let \(c_e=\sum_{k\ {\rm even}} e_k(\sigma_e)\), \(s_e=\sum_{k\ {\rm odd}} e_k(\sigma_e)\), \(w_e=s_e/c_e\). In particular \(c_e\ge1\). Define the local positive envelope
\[
E_i=\Big(\sum_{I\subseteq V_i:\ |I|\equiv |V_i|\bmod2}|\operatorname{Pf}(A_i[V_i\setminus I])|^2\Big)^{1/2}.
\]
For a coefficient obtained by prior fixed vertex deletion, apply this construction to the remaining cluster sets. Otherwise the external source block is retained unchanged, including edges between external rows. This applies to the skew matrices left by the bordered regulator reduction; keep its scalar regulator factor.

Expand the Grassmann exponential one edge at a time along a singular basis. The choice of \(k\) distinct singular modes has absolute coefficient equal to their singular-value product. At a cluster the inserted unit vectors form a wedge of norm at most one even when distinct edge bases are not mutually orthogonal. Pairing that wedge with the corresponding degree of the local Hodge dual of the Pfaffian exterior form is bounded by \(E_i\). Top degree requires the odd-edge subgraph \(H\) to have boundary \(T=\{i: |V_i|\text{ odd}\}\). Thus
\[
|\operatorname{Pf}S|\le(\prod_i E_i)(\prod_e c_e) Z_T,\qquad
Z_T=\sum_{H:\,\partial H=T}\prod_{e\in H}w_e.
\]
All signs are retained in the exact expansion before taking its absolute bound. In particular no native inverse or division by a physical Pfaffian is used.

If \(T=\{a,b\}\), every \(H\) contributing has a simple \(a\)-\(b\) path. Remove one deterministically chosen path from \(H\). The remaining subgraph is even and is edge-disjoint from the path. This gives the inequality \(Z_T\le Z_\varnothing\sum_{\gamma:a\to b\text{ simple}}w(\gamma)\). For more odd vertices remove edge-disjoint paths that decompose the odd boundary into pairs, and sum over pairings and simple path choices. For any even subgraph deterministic cycle decomposition into edge-disjoint simple cycles gives
\[
Z_\varnothing\le \prod_{C\text{ simple cycle}}(1+w(C))\le \exp(\sum_C w(C)).
\]
There is no multiplicity factor here: the union recovers the original edge set. This bound is an option, not permission to discard an extensive vacuum factor.

For \(0\le \sigma_{e,r}\le\eta<1\),
\[
w_e=\tanh\big(\sum_r\operatorname{artanh}\sigma_{e,r}\big)
\le \tanh\big(\frac{\operatorname{artanh}\eta}{\eta}\|B_e\|_*\big);
\]
at \(\eta=0\) take the continuous convention. Without any small singular values one always has \(w_e\le\sum_r\sigma_{e,r}\), since every odd subset can be counted after removing a distinguished element, and the sum over the residual even subsets is bounded by \(c_e\). Consequently if a nonnegative edge-length metric has weighted row bound \(\sup_i\sum_j e^{\alpha\ell_{ij}}w_{ij}\le \rho<1\), then
\[
\sum_\gamma w(\gamma)\le e^{-\alpha d(a,b)}\frac{\rho}{1-\rho}.
\]
Proof: sum all walks of positive length with the tilted weights and use the row bound; every path length is at least \(d(a,b)\). This tests a physical halo graph without demanding a globally admissible background. The condition must still be established on the relevant current-weighted histories and the common envelopes must be controlled relative to the original propagated current. In particular \((\prod E_i)(\prod c_e)Z_\varnothing\) is not the physical current or vacuum denominator. No Ward sign, rubric change, or new point follows.

The companion exact checker exhausts all edge subsets for weighted complete graphs through five vertices, and checks the edge \(s/c\) bound on small integer singular spectra. The checker audits finite combinatorics, not the physical measure.
