# X3: exact native two-arc odd witness under gauge-covariant flowed source compression

Scope: Wilson–Majorana, original transfer and AP state at every cutoff, target same critical gauge/wave/mass history. The working branch rubric n1/research/openai_november_reproduction_20261201/scoring/RUBRIC.md says strict-subpole #53 only controls convergence to zero and that a genuine separated *nonzero* odd observable on the tuned trajectory is required. This note supplies a native compression/relative-contraction criterion on a genuine gauge-covariant block, not a proof of that input. It is not an iid-link or free-coarse substitute.

## 1. Positive native block at fixed original signed AP scale

Use the actual native positive transfer \(T=T_N(\beta_N,m_N)\) on the Gauss-invariant spatial gauge and original Majorana Fock Hilbert space, as in original source transfer at pinned f368a97fba6afa57ba472e898fe71144a4a1aa5d, signal/sources/source_transfer_theorem.md, and the native radial screening note. Keep the full original factors \(T=A^{1/2}KA^{1/2}\), the physical trace (not a fermionic supertrace), and exact original \(Z=\mathrm{Tr}_{\mathrm{phys}}T^N>0\). This uses integrated native Hilbert positivity, not positivity of the pointwise Pfaffian. All statements require the common trajectory remain in the transfer's proved hopping domain. Do not identify that domain with the strict subpole range or assume the critical sequence has been constructed.

Choose the genuine gauge-invariant odd local Clifford cubic \(O\) obtained by contracting three independently normalized spin/position rows with the adjoint color epsilon at their common site (or the prescribed actual gauge-invariant odd curvature-gluino row if localized on that slice). Take \(O\) as a physical Fock **operator**, with its complete coherent insertion \(A^{1/2}OA^{1/2}\) and all CAR contact signs; not the product of three bare coherent symbols. A Hermitian real Clifford blade has the usual factor \(i\). Its AP clock at an integer separated time is the exact Hilbert–Schmidt norm
\[
 C_O(t)=Z^{-1}\operatorname{Tr}(T^{N-t}O T^t O^\dagger)
        =\|V_O\|_2^2,\qquad
 V_O=Z^{-1/2}T^u O T^v,\quad u=(N-t)/2,\quad v=t/2.
\tag{1}
\]
This keeps the two physical arcs. With a Hermitian odd mark one may exchange arcs without changing (1). On even \(N\) with \(3\mid N\), \(t=N/3\) makes \(u,v\) integers. Other parities may use the positive fractional powers of the actual native \(T\) as a bookkeeping expression for the same integer-clock trace, not a different seam or path law. Choose the exact original propagated gauge-invariant current \(S\) with its designated full source factors and \(\mathfrak J_N=\|V_S\|_2\) on the **same** \(T,Z,t\) when using a Ward-current scale. A scalar current signal normalized differently must be converted to this norm using its own declared factors, not identified by word choice.

## 2. Gauge-covariant flowed state map, with exact odd parity

On a spatial slice implement the actual factor-three ordered-link Haar map \(\pi\): every coarse spatial link is the ordered product of its three fine links. At each fixed coarse link replace the distinct last link by that product; Haar invariance gives normalized fibers and exact disintegration. Do not impose a coarse plaquette cap. In the \(3^3\) spatial cell of \(X\), let \(j_U:\mathcal K_c\to\mathcal K_f\) be the one-particle map with value \(27^{-1/2}\operatorname{Ad}U_{x\leftarrow X}\) at each fine site \(x\) in that cell, using the prescribed within-cell spatial root paths and identity on the entire native one-particle spin. Disjoint supports and unitary adjoint paths give \(j_U^\dagger j_U=I\) exactly for **every** fine field, not just a chart near the identity. Gauge covariance is literal:
\[
 j_{U^g}\,g_{\rm root}=g_{\rm fine}\,j_U,\qquad
 \pi(U^g)=(\pi U)^{g_{\rm root}}.
\]
All dimensions here are spatial-slice dimensions. This is an isometry of CAR states, not the four-dimensional path-integral field normalization. The physical fermion wave/spacing factors of the source must be kept separately, exactly as assigned on the same flowed history.

Use exterior second quantization of this one-particle isometry, \(\Gamma(j_U)=\bigoplus_k\wedge^k j_U\), on the native complex one-particle polarisation (the real adjoint site map preserves it). It is an isometry and preserves parity exactly by degree, sending the unused complementary modes to their vacuum only in the chosen **witness subspace**, not deleting them from the original dynamics or trace. Define \(J:\mathcal H_c\to\mathcal H_f\) by
\[
 (J\varphi)(U)=\Gamma(j_U)\varphi(\pi U),\qquad
 (J^\dagger\psi)(V)=\int_{\pi^{-1}(V)}\!\!d\mu_V(U)\ \Gamma(j_U)^\dagger\psi(U).
\tag{2}
\]
The exact normalized Haar disintegration and gauge covariance prove \(J^\dagger J=I\) on the Gauss-invariant Hilbert spaces, including all rough exterior outcomes. The projection \(P=JJ^\dagger\) commutes with parity; it is not the identity and cannot be silently inserted on an intermediate time cut. Formula (2) acts independently at positive Hilbert-space endpoints as an orthogonal projection; it does **not** declare any physical two-child history independent. Repeat (2) spatially using actual ordered-links and hierarchical transport paths from the previous scale: \(J_{1:j}=J_1\cdots J_j\) yields nested projections \(P_j\). If a genuinely flowed rather than decimated gauge coordinate is added, (2) still works with its *actual pushforward reference measure and true conditional fibers* provided it has the same exact local gauge covariance and the chosen \(j_U\) is isometric. It does not replace a flowed distribution by fresh Haar.

## 3. Lower witness and exact omitted-history identity

For every odd Hilbert–Schmidt coarse operator \(Y\) with \(\|Y\|_2=1\), Cauchy–Schwarz in the original native two-arc space gives
\[
 C_O(t)\ \ge\ \|J^\dagger V_OJ\|_2^2\ \ge\
       |\operatorname{Tr}(Y^\dagger J^\dagger V_O J)|^2.
\tag{3}
\]
One may optimize \(Y\) in a finite accessible odd gauge-polynomial test module, without assuming it equals the full unknown witness. This is valid at any admitted original AP mass, including in a signed field regime, since (3) is not pointwise in gauge fields. If the current and \(O=S\) coincide one can read (3) as the same-current certification; if not, use the explicit normalizer \(\mathfrak J_N\) from (1).

Let \(Q_*=I-P\) (not a gauge average), \(B_\ell=J^\dagger T^\ell J\), and \(O_c=J^\dagger OJ\). The naive product \(B_u O_c B_v\) is not the coarse output. The following exact two omitted-history terms repair it:
\[
 J^\dagger T^u O T^v J-B_u O_c B_v
  =J^\dagger T^u Q_*O T^vJ+B_uJ^\dagger OQ_*T^vJ.
\tag{4}
\]
For the chosen odd test \(Y\), their normalized sum of absolute trace errors is bounded by
\[
 \frac1{\sqrt Z}\left[
 \|Q_*T^uJY\|_2\,\|Q_*OT^vJ\|_2+
 \|Q_*O^\dagger J B_u Y\|_2\,\|Q_*T^vJ\|_2
 \right].
\tag{5}
\]
Here the adjoints of the positive powers of the *same* native \(T\) are used, and the error products need not be bounded separately by extensive pressure norms. Relative to the original propagated current the testable smallness criterion is (5) \(\le\epsilon_N\mathfrak J_N\); no proxy partition, bare mass approximation, or gauge-only mark replaces a factor. A witness \(|\operatorname{Tr}(Y^\dagger B_uO_cB_v)|/\sqrt Z\ge(b+\epsilon_N)\mathfrak J_N\) with \(b>0\) then proves \(C_O(t)\ge b^2\mathfrak J_N^2\). If a physical field renormalization \(z_N\) is used, the independent scale requirement \(\liminf_N |z_N|\mathfrak J_N>0\) is indispensable; a normalized ratio to a vanishing current alone is not X3. Equivalently seek an absolute renormalized margin directly in (3). All source choices and wave factors in this test must be the same ones through the exact common gauge and mass history.

The corresponding exact same-history return identity on a split time interval is
\[
 B_{\ell+r}-B_\ell B_r=(Q_*T^\ell J)^\dagger Q_*T^r J.
\tag{6}
\]
For equal arcs \(\ell=r\) the return term is positive and explicitly Gram. Moreover \((Q_*T^\ell J)^\dagger Q_*T^\ell J=B_{2\ell}-B_\ell^2\), an observable on the compressed **actual** history. It is not a square of a gauge-only proxy. In the unequal case, subject the two omitted branches to the same normalized source-conditioned Schatten estimates as (5). One can identify each original-link/wave change with the physical chosen \(\pi,j_U\) in (2), rather than replacing \(B_\ell\) by a fresh one-loop effective transfer. Positivity of equal-arc Gram terms does not license dropping either unequal-arc error or commuting successive \(B_\ell\)'s.

## 4. Quadratic leakage accounting through several spatial scales

On Hilbert–Schmidt operators let \(\mathcal P_j X=P_j X P_j\), selfadjoint orthogonal projections for the Hilbert–Schmidt inner product. Nested \(\mathcal P_j\) give the exact identity
\[
 \|\mathcal P_k V\|_2^2 =
 \|V\|_2^2-\sum_{j=1}^k
 \|(\mathcal P_{j-1}-\mathcal P_j)V\|_2^2,\qquad \mathcal P_0=1.
\tag{7}
\]
One loss is the sum of the three disjoint blocks \( (P_{j-1}-P_j)VP_j\), \(P_jV(P_{j-1}-P_j)\), \((P_{j-1}-P_j)V(P_{j-1}-P_j)\). Thus projection-only transport costs squared relative losses, not their absolute sum. This distinguishes true compression from replacing the intermediate transports by independent background blocks. If testing an approximate projected history, still add its coherent errors (5) separately; (7) does not turn them into squared losses. Viewed across refinement cutoffs, convergence additionally requires a common physical probe family and normalized error summability/Cauchy of their explicit source-bearing compressed values. Nonzero lower liminf by itself is not proof of the joint X3 continuum hierarchy.

## 5. What remains physically open

No existing strict angular/subpole bounded-degree mark has positive physical separated norm under fixed-polynomial renormalization. Equations (3)–(7) hold on that strip too and necessarily lack a uniformly positive native witness there. Our next falsifiable input is (5) small relative to \(\mathfrak J_N\) together with an explicit nonzero coarse odd trace at the **same actual tuned** \(m_N,\beta_N\), or direct certification of (3) at these matched sources. Neither exact Haar spatial slicing, finite positive CAR mass, norm-one free comparator, finite test at \(N=36\), nor clipping on the untuned strip provides that input. Gauge/fermion omitted histories include all modes of the exact original transfer. No score credit or new tuned trajectory is claimed.

Standalone replay `/agent_notes/lattice/odd0242/verify_X3_native_AP_flowed_compression.py` returned exit 0 with 392 exact assertions: noncommuting rational transported 27-site block, one-particle and degree-two Fock isometry, positive exact matrix transfers with all parity sectors, genuine two-arc trace identity, both omitted-history factorizations and their normalized CS lower witness, semigroup return identity, and nested quadratic leakage accounting. It tests the algebra rather than numerically supplying an original interacting critical source margin.


## 6. Exact quadratic two-arc debt for a physically lifted odd mark

The bound (5) permits arbitrary original \(O\), but for a correctly lifted coarse mark it can be sharpened to a **product of two source-tested return Grams**. For a coarse odd Clifford/CAR polynomial \(O_c(V)\), covariant with the original coarse gauge action, build \(O_f(U)\) as the same polynomial with coefficient functions evaluated at \(\pi U\), replacing each coarse annihilation/creation row \(c_c(v)\), \(c_c^\dagger(v)\) by \(c_f(j_Uv)\), \(c_f^\dagger(j_Uv)\). This pointwise CAR embedding preserves the complete finite operator product, including its exact contacts; use its coherent insertion on the original fine path integral, not literal products of symbols. Physical wave and spacing factors multiply this same source. Its degree is unchanged; choosing a few gauge-covariant coarse stencils gives a gauge-invariant odd mark with exact spatial transport inside the chosen blocks. The test support after lifting must still be valid for the intended X3 separated source family.

Since \(j_U\) is an isometry, all CAR relations survive pointwise, and \(\Gamma(j_U)c_c^{(\dagger)}(v)=c_f^{(\dagger)}(j_Uv)\Gamma(j_U)\); the annihilation identity follows either by the contraction formula on wedges or orthogonal decomposition of the one-particle space. By polynomial multiplication and the actual coarse gauge dependence, \(O_fJ=JO_c\), and the same holds for adjoints. Thus \([P,O_f]=0\), including its conditional Haar component, and \(\|O_f\|\le\|O_c\|\) (the local CAR embedding acts as the original polynomial on retained Fock modes tensored with the identity on all complementary modes, in retained-first ordering). This does not remove any complementary dynamical mode from \(T\).

Consequently (4) becomes the much stronger exact identity
\[
 J^\dagger T^u O_f T^v J=B_u O_c B_v+L_u^\dagger Q_*O_fQ_*L_v,\qquad
 L_w=Q_* T^w J,\qquad E_w=L_w^\dagger L_w=B_{2w}-B_w^2\succeq0 .
\tag{8}
\]
Both omitted histories are necessary. For a finite-rank possibly non-Hermitian \(Y\), \(\|Y\|_2=1\), write \(Y=W|Y|\). Cyclicity and Cauchy–Schwarz after splitting the two \(|Y|^{1/2}\) factors show
\[
 \left|\operatorname{Tr}(Y^\dagger L_u^\dagger O_f L_v)\right|
 \le \|O_f\|
   \sqrt{\operatorname{Tr}(|Y^\dagger|E_u)\ \operatorname{Tr}(|Y|E_v)}.
\tag{9}
\]
An even sharper quantity is \(\|O_f\|\,\|E_v^{1/2}Y^\dagger E_u^{1/2}\|_1\), by taking the polar decompositions of the actual \(L_u,L_v\), cyclically transferring their polar partial isometries, and using trace/operator norm duality. Both forms require only compressed actual return Grams tested at the original macro arcs, not traces over an unspecified vacuum sector; (9) has no unweighted leakage trace. For rank-one \(Y=|\xi\rangle\langle\eta|\) the two factors are exactly \(\langle\xi,E_u\xi\rangle\) and \(\langle\eta,E_v\eta\rangle\). Relative to the original propagation current divide by \(\sqrt Z\,\mathfrak J_N\), in the same \((\beta_N,m_N)\) history. To see explicitly that the bound is quadratic in relative *amplitudes*, permit individual source/arc tolerance factors \(\epsilon_u,\epsilon_v\) and any positive scale allotments \(d_u d_v=\sqrt Z\,\mathfrak J_N\); the sufficient tests \(\sqrt{\operatorname{Tr}(|Y^\dagger|E_u)}\le\epsilon_u d_u\), \(\sqrt{\operatorname{Tr}(|Y|E_v)}\le\epsilon_v d_v\) give error at most \(\|O_f\|\epsilon_u\epsilon_v\) in that relative scale. Do not assume the tolerances; this offers a testable physical separation criterion when the flowed, source-matched retained history is known.

Exact lifted-mark intertwining is a legitimate route for producing an odd X3 test with fixed degree; it is not an identity for a different pre-assigned bare local supercurrent. For the latter use (4)–(5), or separately prove its projected physical renormalization and small residual. If the coarse values used in (8) are only approximations to the exact \(B_w\) on a true cutoff history, their normalized errors must also be controlled; positivity of a free or newly selected transfer is irrelevant.

Extended replay (including the lifted-source/adjoint intertwining, bilateral omitted-history equality, the two actual return Grams and exact rational polar-weighted bound) returned exit 0 with 554 checks. The finite polar inequality uses the exact Frobenius norm as a safe upper bound on its finite operator norm; the analytic bound (9) uses the operator norm itself.

