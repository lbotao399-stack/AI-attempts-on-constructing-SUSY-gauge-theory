# Positive original numerator on arbitrarily flat two-history regions

Task cliff40-16, Wilson–Majorana B08, Issue #150. Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, `/root/acceptance_audit`. This is a separate continuation of PR #292 at `731ea6968ccb6b9f9aaf82b65c20de86a95c8619`. The earlier proof packets are unchanged.

## 1. Result and its exact boundary

At the proposed wide negative face `m=-1/2`, for **every** `3|N`, `N>=36`, and `t=N/3`, the complete original two-independent-history numerator integrand is strictly positive on an open product region with positive Haar measure. Both histories there have positive original Pfaffian. The region can lie inside any prescribed neighborhood of the identity links, any positive fundamental-plaquette cap, and any positive upper bound on total original Wilson action.

This rules out a pointwise nonpositive numerator theorem even on an arbitrarily flat, arbitrarily low-action part of this mass face. It does not determine the sign of the unrestricted integral. In particular it does not contradict positivity of the **integrated** reflected current norms: conditioning those norms on a gauge region need not preserve reflection positivity.

Unlike `fixed_negative_face.md`, the construction uses no spatial soft pole, has a uniform fine singular floor, works at each required finite period, and permits the total action to be arbitrarily small. Unlike `full_spectral_sign_ambiguity.md`, its fields are actual compact Wilson links and its source is the original four-leaf clover. No synthetic transfer or additional spectral states are introduced.

## 2. Exact compact links, four leaves, and positive Pfaffian

Use the original generators `T_a=-i sigma_a/2`. At every lattice site take the constant links

\[
 U_0=\frac{(16-\varepsilon^2)I+16\varepsilon T_3}{16+\varepsilon^2},\quad
 U_1=\frac{(16-\varepsilon^2)I+16\varepsilon T_1}{16+\varepsilon^2},\quad
 U_2=\frac{(16-\varepsilon^2)I+16\varepsilon T_2}{16+\varepsilon^2},\quad U_3=I.
 \tag{1}
\]

These are SU(2) matrices for real epsilon, since
`(16-epsilon^2)^2+(8epsilon)^2=(16+epsilon^2)^2`. Their tangent at zero is the indicated original generator. Multiplying the four original based leaves, with the source's orientation in every plane, gives exactly

\[
 F_{01}=\frac{256\varepsilon^2(16-\varepsilon^2)^2}{(16+\varepsilon^2)^4}T_2,
 \quad F_{02}=-\frac{256\varepsilon^2(16-\varepsilon^2)^2}{(16+\varepsilon^2)^4}T_1,
 \quad F_{12}=\frac{256\varepsilon^2(16-\varepsilon^2)^2}{(16+\varepsilon^2)^4}T_3.
 \tag{2}
\]

The remaining three clovers vanish. In particular the full original current has, after division by epsilon squared and taking epsilon to zero, the two terms

\[
 \chi^E/\varepsilon^2\longrightarrow
 \gamma_0\gamma_1\lambda^2-\gamma_0\gamma_2\lambda^1,
 \qquad
 \chi^B/\varepsilon^2\longrightarrow\gamma_1\gamma_2\lambda^3.
 \tag{3}
\]

There is no selection of a single clover leaf in (2) or (3).

At epsilon zero, write `y_mu=1-cos k_mu` only for the following full free-symbol calculation. The original antiperiodic temporal and periodic spatial momenta give

\[
 D_W(-1/2)^\dagger D_W(-1/2)
 =\left[\frac14+\sum_\mu y_\mu+
                 2\sum_{\mu<\nu}y_\mu y_\nu\right]I\ \ge\ \frac14I.
 \tag{4}
\]

This checks every fine momentum. For the links (1), the fundamental link displacement has norm `2|epsilon|/sqrt(16+epsilon^2)`, and its adjoint displacement has norm at most `|epsilon|`. The six changed directed hops therefore give

\[
 \|D_W(U(\varepsilon),-1/2)-D_W(I,-1/2)\|\le6|\varepsilon|.
\]

For `|epsilon|<=1/24` the full singular floor is at least `1/4`. The oriented free Pfaffian at the identity is positive: its symbol remains nonsingular as the real mass moves from positive mass down to `-1/2`. Indeed its squared singular values are
`m^2+2(m+1)sum y_mu+2sum_(mu<nu)y_mu y_nu`; at `m=0` the antiperiodic temporal prescription excludes the only possible zero. The positive-mass orientation is the original one. Continuity and the just-proved full gap then keep the original Pfaffian strictly positive throughout this epsilon interval. This argument is about the complete physical matrix, not a reduced block.

The three nontrivial plaquette planes have identical exact fundamental deficit

\[
 1-\tfrac12\operatorname{tr}U_p
 =\frac{8192\varepsilon^4}{(16+\varepsilon^2)^4}.
\]

Consequently the original energy, defined by `exp(-beta E)`, is

\[
 E(U(\varepsilon))
 =\frac{24576N^4\varepsilon^4}{(16+\varepsilon^2)^4}
 \le\frac38N^4\varepsilon^4.
 \tag{5}
\]

Every fundamental plaquette chord is at most `epsilon^2/2`. Thus both total action and every local curvature can be made arbitrarily small at each required finite period.

## 3. Complete original conditional source readers

Only inside the positive-Pfaffian neighborhood just established, divide each complete fine Berezin source coefficient by that same field's vacuum coefficient. Use exactly the original readers
`ell_1(G)=tr(CG)` and `ell_2(G)=tr(C gamma_0 G)`, and the original definitions of `c_i,s_i,tau_i`. These are conditional scalar readers, not positive thermal norms. The original gauge integral is not performed or replaced in this calculation.

The complete spatial sum at epsilon zero selects zero spatial momentum by Fourier orthogonality. All other modes were retained in (4); this is an exact sum identity for the original source, not a change of source. Put

\[
 f=\frac{2^{1-t}}{1+2^{-N}},\qquad
 g=\frac{2^{1-N+t}}{1+2^{-N}}.
 \tag{6}
\]

Both original temporal arcs are present. The exact zero-spatial-momentum inverse at the separated clock is

\[
 D_W(I,-1/2)^{-1}(t,0)
 =\frac12\big[(g-f)I+(g+f)\gamma_0\big].
 \tag{7}
\]

For example (7) follows by summing the finite geometric inverses of the two temporal shift directions with the original shift satisfying `T^N=-I`. The original negative Majorana Gaussian has covariance `D_W^-1 C^-1`; no vacuum orientation or source ordering is changed.

For any original curvature bivector, `C^-1(gamma_mu gamma_nu)^T=-gamma_mu gamma_nu C^-1`. Thus the electric factors in (3) reverse the gamma-zero coefficient of (7), whereas the magnetic factor preserves it. The three leading color rows are orthogonal. Direct full spin traces now give

\[
\begin{array}{ll}
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}c_1
      =6(g-f),&
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}c_2
      =-2(f+g),\\[3pt]
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}p_+
      =2g-4f,&
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}p_-
      =2f-4g,\\[3pt]
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}Q_+
      =-4f,&
 \displaystyle\lim_{\varepsilon\to0}\varepsilon^{-4}Q_-
      =-4g.
\end{array}
 \tag{8}
\]

Here `p_±=(c_2±c_1)/2` and `Q_±` are precisely the inherited spin readers. Equation (8) uses the bare canonical source units of `original_condition.md`; it does not divide by the gauge coupling. The original complete current and its electric component enter the mixed reader. At this leading coefficient their electric–magnetic cross terms vanish because the colors differ; those terms at nonzero epsilon remain in the exact source.

The centered differences, with no continuum replacement, obey

\[
 \partial_0^c f=-\frac34 f,\qquad
 \partial_0^c g=\frac34 g.
\]

Using the exact current identity `S_0=gamma_0 chi-2T_0`, or directly tracing both complete currents, yields

\[
\begin{aligned}
 \lim_{\varepsilon\to0}\varepsilon^{-8}
       (s_2\tau_1-s_1\tau_2)
 &=9(f^2-g^2)>0,\\
 \lim_{\varepsilon\to0}\varepsilon^{-8}
       (c_1\tau_2-c_2\tau_1)
 &=-12(f^2-g^2)<0.
\end{aligned}
 \tag{9}
\]

Since `f/g=2^(N-2t)=2^(N/3)>1`, both signs are strict for every required period. Analyticity of the finite inverse on the full gap neighborhood makes the displayed limits exact leading Taylor coefficients, so these strict signs hold for all sufficiently small positive epsilon at each fixed period. No uniform-in-period epsilon threshold is claimed or needed for the obstruction.

As a check on normalization, the ratio of the two limits in (9) is exactly `-3/4`, the centered bare negative-mass value. The conditional numerator has positive sign because its conditional determinant has negative sign. The unrestricted reflected norms and determinant are different, gauge-integrated objects.

## 4. An open region for the two genuinely independent histories

The original raw numerator is the double integral of

\[
 e^{-\beta E(U)-\beta E(V)}p(U)p(V)
 \big[s_2(U)\tau_1(V)-s_1(U)\tau_2(V)\big],
 \qquad p(U)=\operatorname{Pf}(CD_W(U))/\operatorname{Pf}C.
 \tag{10}
\]

Every source reader in (10) is the complete conditional reader defined above. The two integrations in the original expression remain independent; (10) is used on the established positive neighborhood only. Away from invertible fields the original global expression remains its undivided polynomial source formulation.

For independent histories the exact bracket in (10) is

\[
\begin{aligned}
 s_2(U)\tau_1(V)-s_1(U)\tau_2(V)
 ={}&2\big[(\partial_0^c p_+)(U)(\partial_0^c Q_-)(V)
          -(\partial_0^c p_-)(U)(\partial_0^c Q_+)(V)\big]\\
 &-4\big[(\partial_0^c Q_+)(U)(\partial_0^c Q_-)(V)
          -(\partial_0^c Q_-)(U)(\partial_0^c Q_+)(V)\big].
\end{aligned}
\]

The second line changes sign under history exchange. It cancels in the original product integral, and in the symmetrized integrand, but need not vanish in a general unsymmetrized integrand. We retain it. The calculation below uses the original `s_i(U) tau_j(V)` expression; at its leading coefficient the two histories' complete rows are proportional, so this antisymmetric term vanishes there.

The construction need not put both centers on the diagonal. Choose `U=U(epsilon)` and `V=U(2epsilon)`. The exact leading mixed-reader calculation gives

\[
 \lim_{\varepsilon\to0}\varepsilon^{-8}
 \big[s_2(U(\varepsilon))\tau_1(U(2\varepsilon))
      -s_1(U(\varepsilon))\tau_2(U(2\varepsilon))\big]
 =144(f^2-g^2)>0.
 \tag{11}
\]

The exchanged expression has the same leading value. Choose epsilon small enough that both are positive and `2epsilon<1/24`. By continuity there are full product-link open neighborhoods of these two distinct centers on whose Cartesian product both expressions remain positive. Shrink the neighborhoods to keep the Pfaffians positive and meet any prescribed strict link, curvature and total-action caps. They have positive product Haar measure. The Wilson weight at any finite `beta>0` is positive there, so the actual integral of (10) restricted to this product region is strictly positive. The same is true of the symmetrized two-history integrand. This is not a diagonal set of Haar measure zero and does not identify the two histories.

The unrestricted numerator may still be negative because contributions elsewhere remain present. The conclusion is that its negative sign cannot follow from a pointwise nonpositive current determinant or from a flatness/low-action restriction alone. The temporal gauge integrations responsible for the signed electric covariance, or another genuinely signed integrated estimate, are essential.

## 5. Source audit and verification scope

The adjacent source manifest pins the original Wilson matrix, all four clover leaves, canonical orientation, two scalar source readers and the two-spin identity. It also pins both earlier PR #292 obstruction notes for the novelty comparison. The adjacent verifier uses exact quaternion polynomials for all leaves, the complete four-dimensional Clifford matrices, finite antiperiodic shift inverses of both parities, the actual centered differences and every leading source reader in (8)–(11). It checks the action and gap identities, both independent histories, and controls for deleting a current component or the reverse arc.

These checks do not evaluate the unrestricted Wilson gauge integral. This result supplies no B08.3.3 sign, physical mass root, cutoff-uniform comparison or score increase. Distinct review is required before treating this packet as accepted.
