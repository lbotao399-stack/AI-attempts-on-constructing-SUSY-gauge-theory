# Exact nonlinear coarse axial Ward vector after integrating the overlap gauge field

This provides an action/source bookkeeping refinement for the actual first hard overlap block under its original normalized lifted vacuum law. It is not a proof of continuum symmetry, running C13 bounds, or positivity of the physical retained Pfaffian quotient.

At fixed coarse background let \(\mu\) be the actual normalized positive source-free **lifted** gauge Pfaffian law. Denote the exact retained Majorana skew block by \(A_U=C_cD_U\), with retained Grassmann coordinates \(\chi\). Write \(q_U=\chi^\top A_U\chi/2\) and \(\rho(\chi)=E_\mu e^{q_U}\). The constant coefficient is \(\rho(0)=1\), so \(\rho\) has an exact inverse as a finite Grassmann polynomial; this is not a division by the possibly zero physical vacuum obtained by subsequently integrating \(\chi\). Retain any original transported spectators and mixed contacts as insertions; first state the identity without external tags.

Suppose the fixed-field overlap block obeys \(\{\gamma_5,D_U\}=2c D_U\gamma_5D_U\) (for the actual ratio-three block \(c=2/3\) in its fixed normalization). With the actual charge conjugation conventions \(C_c\gamma_5=\gamma_5^\top C_c,\ C_cD_U=D_U^\top C_c\), set \(G_U=\gamma_5(1-cD_U)\) and the even infinitesimal vector \(V_U(\chi)=G_U\chi\). Direct multiplication gives \(G_U^\top A_U+A_UG_U=0\); the fixed action is invariant and \(\sum_i\partial_i(V_U)_i=\operatorname{Tr}G_U\). Define the exact polynomial nonlinear coarse vector and conditional index
\[
 \bar V(\chi)=\rho^{-1}E_\mu[e^{q_U} V_U(\chi)],\qquad
 \bar\nu(\chi)=\rho^{-1}E_\mu[e^{q_U}\operatorname{Tr}G_U].
\]
Using left Grassmann derivatives, \(\mathrm{div}\,(\rho\bar V)=\rho\bar\nu\) exactly. In fact the product derivative term with \(e^{q_U}\) is the negative of \(V_U\cdot\partial e^{q_U}\), which is zero by invariance, and the remaining divergence is its trace. Therefore for every polynomial spectator \(P\),
\[
 \int d\chi\,\rho\,\bar V\cdot\partial P=\int d\chi\,\rho\,\bar\nu P
\]
with the fixed original orientation. The same algebra handles an additional original field-dependent spectator before integrating \(U\) by retaining its own \(E_\mu[e^{q_U} V_U\cdot\partial P_U]\); one cannot replace \(P_U\) by an independent gauge average unless its exact mixed coefficients are included. At fixed external \(B\) A09 supplies the finite quarter-turn **phase** after the actual microscopic contact map; the continuous averaged vector field above is not an assertion that conditional averaging of finite rotations is a representation of the axial group.

In particular at retained field degree three the axial generator is not the averaged linear GW generator alone. Set \(M=E_\mu D_U\). Expanding the exact ratio gives
\[
 E_\mu[D_U e^{q_U}]/\rho
 =M+\tfrac12\,\chi^\top\operatorname{Cov}_\mu(D_U,A_U)\chi+O(\chi^4).
\]
Indices in this displayed contraction act on the \(\chi\)-slots of \(A_U\); \(D_U\) retains its two output matrix indices. Thus the cubic transformation is \(-c\gamma_5\operatorname{Cov}_\mu(D_U,q_U)\chi\). At the same order the effective action is \(\log\rho=E_\mu q_U+\tfrac12\operatorname{Var}_\mu(q_U)+O(\chi^6)\); the quartic coefficient is the full signed exterior covariance, not an unsigned product. If \(W_{\rm eff}=\log\rho\), the exact polynomial divergence law equivalently reads
\[
 \mathrm{div}\,\bar V-\bar V\cdot\partial W_{\rm eff}=\bar\nu .
\]
This shows at the exact coefficient level where the degree-two defect from using \(M\) alone must go: the cubic-vector divergence and the source-dependent index terms share the same gauge law, while the quartic and higher terms participate in the higher-degree identities. A variance-induced positive term in the Hermitian part of \(M\) cannot be interpreted as an actual relevant mass without proving that these genuine coarse terms and contacts cancel or are controlled. The already closed A09/E01 finite gates do not control this source-weighted interacting remainder, which remains C13/E07 work.

## Exact degree-two cancellation and the index contact

With \(J=\gamma_5 C_c^{-1}\), \(J^\top=-J\), write \(W=E_\mu[(D_U-M)^\dagger(D_U-M)]\). The cubic vector is \(-cJ\,\operatorname{Cov}(A_U,q_U)\chi\). Applying left derivatives to its even quadratic coefficient and to its final odd coordinate separately gives
\[
 \mathrm{div}\,\bar V^{[3]}
 =c\chi^\top E_\mu[(A_U-\bar A)J(A_U-\bar A)]\chi
   -c\,\operatorname{Cov}_\mu(\operatorname{Tr}(J A_U),q_U).
\]
By \(\gamma_5\)-Hermiticity the first term is \(c\chi^\top C_c\gamma_5 W\chi\). The second is exactly the quadratic part of \(\bar\nu\), since \(\operatorname{Tr} G_U=-c\operatorname{Tr}(J A_U)\). Separately, the averaged fixed-field GW law gives
\[
 \bar V^{[1]}\cdot\partial(E_\mu q_U)
 =\tfrac12\chi^\top(G_M^\top\bar A+\bar A G_M)\chi
 =c\chi^\top C_c\gamma_5 W\chi .
\]
Hence the positive mean-kernel GW defect is compensated by the actual cubic vector divergence, with an explicit surviving index conditional contact. On a single index component the trace covariance term vanishes, but it cannot be silently erased when averaging disconnected compact configurations. This coefficient identity and its signs were independently reviewed. A separate finite exterior-algebra replay passed 54,096 exact test coefficients and 56 negative controls for using the linear mean vector alone; it does not substitute for the actual overlap block estimates or the original axial source map.
