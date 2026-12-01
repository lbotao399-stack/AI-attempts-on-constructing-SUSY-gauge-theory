# Local capping of high electric representations in the signed physical state

Use the original compact Wilson gauge action and one Wilson–Majorana adjoint fermion with antiperiodic time. The bare mass lies in a fixed compact interval \(J\subset(-1,\infty)\), \(\beta\ge1\), all spatial sides are at least two, and the temporal extent is \(N_t\). The probability below is the positive joint Peter–Weyl irrep law at one temporal transfer boundary. Its normalization is the original physical signed partition. Let \(\nu_e=2j_e+1\) denote the irrep dimension on spatial link \(e\).

For a finite set of spatial edges \(S\), let \(\partial S\) be all edges outside \(S\) incident to a vertex of \(S\). Take \(A\subset S\), \(R\ge\beta\), and \(u\ge C_0 R\), with an absolute \(C_0\). There are constants independent of all volumes such that
\[
 \mathbb P_m\big(\nu_e\ge u\ (e\in A),\ \nu_f\le R\ (f\in\partial S)\big)
 \le \min\!\left\{1,\exp\!\left[(8\beta+C_J)|S|
        +\frac{C|S|}{N_t}\log(2+R)-c|A|u\log(u/\beta)\right]\right\}.
 \tag{1}
\]
In particular a specified spatial cycle whose edges all have spin dimension at least \(B'\beta\), with all incident outside edges at most \(B\beta\), has mass-free cost \(e^{-c_{B'}\beta |S|}\) when \(B'\) is sufficiently large compared to the fixed \(B\). This is an unconditional event with an included boundary requirement. It does not claim a bound pointwise in an arbitrarily high exterior irrep sector.

For homogeneous bare mass this gives a volume-independent uncut one-bond second moment
\[
 \mathbb E_m\nu_e^2 \le C_J\beta .
 \tag{2}
\]
The proof uses the density of high edges inside every nested component, including high edges in child components that do not contain the root. It applies on the original cubic logarithmic trajectory, since no volume or mass-times-volume factor occurs.

## One-boundary mark and local cutting cost

Write \(D=vF_m\) for the canonical positive Fock multiplication on a spatial slice, where \(v=e^{-\beta S_{\mathrm{sp}}}\) and \(F_m\) is the full Wilson Fock density. Let \(K=\prod_e K_{\beta,e}\) be the positive temporal gauge convolution. The transfer \(T_D(L)=L^{1/2}D L^{1/2}\) has the same nonzero spectrum as \(D^{1/2}L D^{1/2}\) for any of the positive convolutions used below. All operators commute with the local gauge action and are restricted to the same physical Hilbert space. For the projection \(H\) of the event in (1), the exact one-boundary numerator is
\[
 \operatorname{Tr}_{\rm phys}\big((D^{1/2}K D^{1/2})^{N_t-1}
                         D^{1/2}K H D^{1/2}\big).
\]
Each irrep projection is positive and commutes with \(K\). Schatten Hölder therefore gives
\[
 \mathbb E_m H \le [Z_D(K H)/Z_D(K)]^{1/N_t},
 \qquad Z_D(L)=\operatorname{Tr}_{\rm phys}T_D(L)^{N_t}.
 \tag{3}
\]
This is the original transfer definition of the irrep law, not an absolute-Pfaffian comparison.

Delete from \(v\) the spatial plaquette terms that contain an edge of \(S\), and delete from the two spatial Wilson Fock matrices \(A,B\) just the hopping contributions of those edges. Call the resulting multiplication \(D_0=v_0F_0\). It is independent of the gauge coordinates of the selected edges and gauge invariant under the combined action on exterior gauge coordinates and all Fock modes. An edge belongs to at most four spatial plaquettes, each of price at most two, so \(e^{-8\beta |S|}v_0\le v\le v_0\).

The Fock comparison is \(e^{-C_J|S|}F_0\preceq F_m\preceq e^{C_J|S|}F_0\). For each edge, interpolate its hopping coefficient from zero to one. The canonical one-particle matrix stays uniformly positive, since all hopping weights are in \([0,1]\), and the Wilson diagonal remains \(4+m\). The row estimate of the hopping form gives \(B\ge(1+m)I\) along the path. The pairing matrix has a uniform norm. In the factorization \(F=L N(B)L^\dagger\), \(L=e^{-c^TAc/2}\), \(N(B)=\det B\,\Gamma(B^{-1})\), the derivative of the pairing exponent is a quadratic operator with fixed endpoint support. Its two half-conjugated versions have uniformly bounded norm by the canonical linear half-conjugation estimate. For \(C=B^{-1/2}\dot B B^{-1/2}\), the normalized derivative of \(N\) is \((\operatorname{Tr}C)I-d\Gamma(C)\), of norm at most \(2\|C\|_1\). This is uniformly bounded by the fixed rank of \(\dot B\). The congruence back to \(F\) is unitary in the normalized derivative. Thus \(-C_J F\preceq \dot F\preceq C_JF\) along the interpolation. Integrate the quadratic form inequality for each edge. This proves the Fock comparison with no dependence on exterior links or the mass times volume.

Min–max in \(T_D(L)\) for the positive operators \(L=K,KH\) now bounds the right side of (3) by
\[
 \exp[(8\beta+C_J)|S|]\,[Z_{D_0}(K H)/Z_{D_0}(K)]^{1/N_t},\tag{4}
\]
where \(C_J\) includes both Fock factors. All historical conditional transformations are absent from this comparison. Only the transfer multiplication on the specified local edges has been changed in the auxiliary numerator and denominator.

## Projector, exterior charges, and the capping map

Factor the one-slice kinematic Hilbert space into the gauge coordinates of \(S\) and the exterior gauge–Fock space. The local gauge group is the product of \(SU(2)\) at spatial vertices. Peter–Weyl on the selected edges gives their endpoint factors \(V_{j_e}\otimes V_{j_e}^*\) for a fixed list \(\mathbf j\). The exterior space decomposes into multiplicities \(\mathcal M_{\mathbf s}\) of the product site representation \(\bigotimes_v V_{s_v}\). Replace the exterior convolution in the denominator of (4) by its projection to \(\nu_f\le R\) on all \(f\in\partial S\); this decreases the denominator by Loewner order and min–max. The numerator already has exactly this exterior cutoff. In its positive sandwich representation the exterior transfer is supported in that projected subspace, and it acts on each multiplicity \(\mathcal M_{\mathbf s}\) identically on the representation factors. At a vertex of \(S\), \(s_v\le3R+2\), since each incident exterior spin is at most \((R-1)/2\) and the local Fock spin is at most two. The latter follows by taking the exterior algebra of two adjoint spin-one copies.

At fixed exterior labels \(\mathbf s\), the physical invariant multiplicity for the internal labels \(\mathbf j\) is \(\prod_v m_v(\mathbf j,s_v)\), where
\[
 m_v(\mathbf j,s)=\dim\operatorname{Hom}_{SU(2)}
          \left(V_s,\bigotimes_{e\in S\,\ni v}V_{j_e}\right).
\]
At a vertex not touching \(S\) the corresponding invariant enforces \(s=0\). The exterior nonnegative trace weight \(Z_{\mathbf s}\) is the same in the marked numerator and in the restricted denominator. The remaining internal sums have exact weights
\[
 \prod_{e\in S} a_{\nu_e}(\beta)^{N_t}\,\prod_v m_v(\mathbf j,s_v),
 \tag{5}
\]
restricted in the numerator by \(\nu_e\ge u\) on \(A\). No independent-link bound at fixed unconstrained exterior representation is substituted here. The charge decomposition keeps the true Gauss projector.

Let \(n_e=2j_e\), and fix an integer \(L\ge 6R+5\) with \(L\le 6R+6\). Map \(n_e\) to \(n_e'=n_e\) for \(n_e\le L\), and to \(L-((n_e-L)\bmod2)\) for \(n_e>L\). This preserves parity, never raises a spin, and is one-Lipschitz on the integer line. It preserves every feasible invariant. To verify this, the elementary Clebsch–Gordan conditions for an invariant of the incident spins and \(s_v\) are even total doubled spin and each doubled spin at most the sum of all the others. At valence one the internal spin equals \(s_v\), hence is below the cap. At valence two the difference bound is preserved by the one-Lipschitz map, and the sum still bounds \(s_v\), since a clipped label alone is at least \((L-1)/2\ge s_v\). At higher valence the same sum assertion holds. For any proposed maximal internal edge, if all other edges are unchanged its bound follows from lowering it. If another edge was clipped, the sum of the other doubled spins is at least \(L-1\), whereas the proposed maximum is at most \(L\). Parity excludes a deficit of one. Thus the capped configuration has \(m_v(\mathbf j',s_v)\ge1\) at every vertex. The conditions just used follow also by pairing fundamental slots between different representation factors after symmetrization, or by iterating the SU(2) Clebsch–Gordan interval rule.

The total old-to-new multiplicity ratio is bounded by \(\prod_e\nu_e^2\), since \(m_v(\mathbf j,s_v)\le\prod_{e\ni v}\nu_e\) and each edge has two endpoints. The capped labels all satisfy \(\nu_e'=n_e'+1\le L+1\). The preimage of any capped interior label below the two cap values is a single unchanged label; at a cap value it is a subset of the greater or equal labels with the same parity.

## Kinetic gain and the probability bound

For the Wilson convolution \(a_\nu(\beta)=2e^{-\beta}I_\nu(\beta)/\beta\). The power series gives \(a_{\nu+1}/a_\nu\le\beta/[2(\nu+1)]\). Monotonicity \(a_{\nu+1}/a_\nu\le1\) also follows from \(\beta I_\nu'/I_\nu\le\sqrt{\beta^2+\nu^2}\) and the adjacent Bessel derivative identity. If \(\nu_e'\) is a cap value, then \(\nu_e'\ge L\ge6\beta\); the power-series bound controls the preimage sum geometrically. For each unrestricted edge and fixed prescribed capped label,
\[
 \sum_{\nu:\,\mathrm{cap}(\nu)=\nu'}\nu^2
                   (a_\nu/a_{\nu'})^{N_t}\le C(1+R)^2.
\]
For an edge in \(A\), impose also \(\nu\ge u\ge 2(L+1)\). Along the last at least \(\nu/3\) ratios from \(\nu'\) to \(\nu\) the power-series bound is at most \(\beta/\nu\), and the earlier ratios are at most one. Consequently its preimage sum is at most \(C e^{-c N_t u\log(u/\beta)}\), with universal constants, by absorbing the polynomial \(\nu^2\) and summing the exponential tail. The same inequalities hold with any additional restrictions on the preimage dropped.

Group the internal numerator sum in (5) by capped label. The ratio of the original weight to the corresponding allowed denominator weight is bounded by the product of the one-edge preimage sums just proved. This is uniform in \(\mathbf s\), so the nonnegative exterior weights cancel in the comparison. Take the \(1/N_t\) power and use (4). This proves (1). For a cycle with boundary cutoff \(R=B\beta\) and every internal label above \(B'\beta\), the gain per internal edge is \(cB'\beta\log B'\) and absorbs the local cut/entropy cost. The number of simple cycles of length \(k\) containing a fixed bond is at most a fixed constant to the power \(k\), so the bound remains summable over such cycles.

## Nested components and density of the surviving high edges

Fix \(u\ge q B_0\beta\), where \(q\) and \(B_0\) are fixed large constants chosen below. Put \(\tau_k=u/q^k\) for \(0\le k\le L\), with \(L=\lfloor\log_q(u/(B_0\beta))\rfloor\), so \(\tau_L\in[B_0\beta,qB_0\beta)\). Let \(H_k=\{e:\nu_e\ge\tau_k\}\). Its components use edge adjacency through endpoints. For a level-\(k\) component \(S\), with \(k\ge1\), set
\[
 A_k(S)=S\cap H_{k-1},\qquad w_k=\tau_{k-1}\log(\tau_{k-1}/\beta).
\]
Here \(A_k(S)\) includes every level-\((k-1)\) child component in \(S\). The boundary labels of \(S\) are below \(\tau_k\), by maximal connectedness. Use \(R_k=\lceil\tau_k\rceil\) in (1), and choose \(q\) so that \(\tau_{k-1}\ge C_0 R_k\). For any fixed possible sets \(S,A_k(S)\) the event is then bounded by the exponential in (1), with gain \(c w_k |A_k(S)|\).

Let \(G_k=C_J\beta+(C/N_t)\log(2+\tau_k)+C_{\rm geom}\), large enough to absorb the cut and counting coefficients below. Choose \(\epsilon>0\) sufficiently small and put \(L_k=\epsilon w_k/G_k\). A component is usable if \(|S|\le L_k|A_k(S)|\). In the spatial line graph a connected size-\(s\) set containing a fixed edge has at most \(C_d^s\) choices, by traversing a spanning tree with a walk of length \(2s-2\). There are at most \(2^s\) choices for its subset \(A_k(S)\). The cost of this count is included in \(G_k s\). Thus for each possible previous high count \(a=|A_k(S)|\), the usable components containing a fixed root, summed over their sizes \(a\le s\le L_k a\) and shapes, cost at most \((1+L_k a) e^{-c w_k a/2}\). The polynomial factor is absorbed by a smaller exponential constant since \(w_k\) is bounded away from zero. Summing over \(a\ge a_*\) gives at most \(C e^{-c' w_k a_*}\).

Write \(v_k=\tau_{k-1}/\beta\). The per-edge cost satisfies \(G_k\le C_J(\beta+\log v_k)\), since \(N_t\ge1\), \(\beta\ge1\), and \(\log\beta\le\beta\). Consequently
\[
 L_k\ge c_J v_k\frac{\beta\log v_k}{\beta+\log v_k}\ge c_J' v_k .\tag{6}
\]
For large fixed \(B_0\), all these \(L_k\) are at least \(w_k/w_{k+1}\) whenever the latter is used, since that ratio is at most \(2q\). If the root edge is in \(H_0\) and its first usable ancestor is at level \(k\), its ancestor sizes before then have each grown by at least \(L_j\). Indeed \(A_j(S_j)\) contains its full preceding component \(S_{j-1}\). The current \(a\) is thus at least \(\prod_{j<k}L_j\), starting with one root edge. This gives \(w_k a\ge w_1\) by (6) and the ratio inequality. The sum over the \(L\) possible first usable levels is bounded by
\[
 C_J e^{-c_J u\log(u/\beta)}\tag{7}
\]
with adjusted constants. This bound uses no upper limit on \(u\) in terms of the volume.

It remains to count edges that have no usable ancestor. Let \(B_k\subset H_0\) be the top-level edges whose containing components at every level from one through \(k\) are unusable. For any level-\(k\) component \(S\), deterministically
\[
 |B_k\cap S|\le |S|\prod_{j=1}^k L_j^{-1}.\tag{8}
\]
The proof is by induction. It is vacuous if \(S\) is usable. Otherwise the level-\((k-1)\) components contained in \(S\) partition \(A_k(S)\). The preceding bounds for those components sum to at most \(|A_k(S)|\prod_{j<k} L_j^{-1}\). For an unusable component \(|A_k(S)|<|S|/L_k\), giving (8). Counting all high children in the usable test is what makes this density argument possible.

Summing (8) over the bottom components gives \(|B_L|\le |H_L|\prod_j L_j^{-1}\). The homogeneous physical law is invariant under spatial translations. In the orientation of a fixed root edge there are \(V_s\) translations, so its probability of belonging to \(B_L\) is at most \(V_s^{-1}\mathbb E_m |B_L|\). The uniform [signed irrep first moment][spectrum] gives
\[
 \mathbb E_m\phi_\beta(\nu_e)\le C_J,
 \qquad \phi_\beta(\nu)=\sqrt{\beta^2+\nu^2}-\beta.
\]
Thus \(\mathbb E_m|H_L|\le C_J V_s/\beta\), because \(\tau_L\ge B_0\beta\). Finally (6) gives \(\prod_{j=1}^L L_j\ge C^{-1}\exp(c\log^2(u/\beta))\). Indeed the sum of \(\log v_j=\log(u/\beta)-(j-1)\log q\) is quadratic in the number of levels, and the additional \(L\log c'_J\) changes only its linear term. Decreasing the constant covers the bounded range of \(u/\beta\) near its lower threshold. Combining (7) and (8) gives the uniform tail
\[
 \mathbb P_m(\nu_e\ge u)
   \le C_J e^{-c_J u\log(u/\beta)}
       +\frac{C_J}{\beta}e^{-c_J(\log(u/\beta))^2},
       \qquad u\ge q B_0\beta .\tag{9}
\]

Below the threshold in (9), \(\min(\nu,qB_0\beta)^2\le C_J\beta\phi_\beta(\nu)\). Its expectation is \(O_J(\beta)\). Above threshold integrate the tail against \(2u\,du\), or sum its integer analogue. In the second term of (9), substituting \(u=\beta v\) leaves \(\beta\) times a finite integral \(\int v e^{-c_J\log^2 v}\,dv\). The first term has bounded integral. This proves (2), uniformly in every spatial and temporal volume. The same argument gives \(\mathbb E_m(\nu/\beta)^p\le C_{J,p}/\beta\) for every fixed \(p\ge2\), using the second moment on the truncated region and (9) in its tail. This last bound is weaker than Gaussian moments of all orders and has constants depending on the degree.

## Consequence for the full two-source electric clover

Use the exact [electric difference and coherent-half reduction][difference]. For the aligned midpoint contribution of one orientation, write \(J_r=(2/\beta)\sum_{x,a} C_{x,a}X^a_{\ell(x)}\), where \(C_{x,a}\) is the bare one-field coherent half with spatial row \(r(x)\). The Clifford color indices are unchanged. Operators on distinct links commute in the gauge factor, and the bare canonical fermions at different sites anticommute. Thus
\[
 J_r^\dagger J_r+J_rJ_r^\dagger
 \preceq C\sum_x|r(x)|^2(\nu_{\ell(x)}^2-1)/\beta^2.
\]
For the other orientation one uses the right gauge generator, with the same Casimir. Equation (2) bounds both thermal squared norms by \(C_J\|r\|_{\ell^2}^2/\beta\) without a Fourier cutoff. The original two coherent halves of each electric face differ from aligned midpoint choices by exact local slice terms from the Haar electric-difference identity. Those terms already satisfy the same bound. Summing the four original leaves, carrying their spin factors, and applying the exact physical trace two-source Cauchy–Schwarz gives
\[
 |\langle (F_{0i}^{\rm cl}\lambda)_r(t)
            (F_{0j}^{\rm cl}\lambda)_s(t')\rangle_m|
 \le C_J\beta^{-1}\|r\|_{\ell^2}\|s\|_{\ell^2}
\]
for cyclic time separation at least two. The exact original normalization and full uncut clover coefficients are retained. Magnetic clover insertions at a separate slice can also be paired with an electric one using the corresponding magnetic thermal norm. These estimates concern the fine dimensionless curvature, without its physical inverse-spacing rescaling. The signed source norm with arbitrary joint gauge spectators and the absolute-Pfaffian ratio require additional bounds.

[spectrum]: signed_thermal_electric_spectrum.md
[difference]: signed_thermal_electric_difference.md
