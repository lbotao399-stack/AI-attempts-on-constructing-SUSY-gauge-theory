# Exact energy envelopes and the limits of two proposed transfers

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, background/locality agent.
Task stage45-energy-rough-20261124, Issue 91 under parent Issue 72.
Input 8316bf4e302d1e3c734f433907e174c983628666.

This inspects the actual defect polynomial and opposite quadratic in
[grouped_history_majorana_reference.md](grouped_history_majorana_reference.md)
against the complete scalar energy class in
[classical_energy_component.md](../scalar/classical_energy_component.md).
The global finite-cost treatment in the mixed-forest theorem is valid
without the energy transfer considered here. The following stronger
gauge-coefficient calculation is useful, but its qualifications matter.

## 1. A full singular history; why starting curvature is insufficient

Take the actual thermal fine torus with periods \(9,9,9,9\). All fine
links are identity except the temporal seam, where they equal \(i\sigma_3\).
Its fundamental plaquettes are identity. The adjoint seam cancels the
thermal spin sign on the two transverse color directions. Consequently
the original full Wilson operator at zero mass annihilates a constant
spinor in either of those directions, with every spinor entry retained.

On the intermediate \(3^4\) lattice use the periodic pure-gauge frames
\(\exp(i\pi x_1\sigma_3/3)\). The full next forest transports are their
inverses from the original root. The complete three-term rotation sum
annihilates the same two transverse colors, because
\[
                  1+e^{2\pi i/3}+e^{4\pi i/3}=0.
 \tag{1}
\]
The original first average has coefficient \(1/9\) on all 81 fine sites.
Its full product with the second average has coefficient \(1/81\) on
all 6561 starting sites, and remains a coisometry. Thus the exact
physical two-step precision has eight complete-spinor test directions
with
\[
 Q_{\rm history}\lambda=0,\qquad
 \left[D_W(0)+\frac14Q_{\rm history}^{\dagger}Q_{\rm history}\right]
                                                    \lambda=0.
 \tag{2}
\]
These are tests of the entire operator, not fields removed from its
integral. The intermediate fundamental plaquettes also are identity.
Its interlevel defects are nonzero: there are 81 spatial defects of
adjoint chord square three and 27 seam defects of square four, with
complete sum 351. The new potential therefore sees this history.
It violates the earlier GOOD-history interlevel condition; it is not
a counterexample to that restricted theorem.

The exact verifier checks all fine constant-direction actions in the
pinned gamma basis, all original forest paths and both complete
plaquette families. Its separate twelve-coordinate exterior check
retains all 4096 source masks at each tested mass/reference pair,
including zero physical mass and the saturated coefficient. It does
not enumerate the exterior algebra of the whole \(9^4\) lattice.

## 2. The coherent local staircase at every level

Let \(\bar U(z)\) be the actual terminal coarse field in its Pauli chart.
At level \(t\), put its usual local staircase on cells of side \(L/3^t\):
internal links are identity and a boundary link is the corresponding
terminal coarse link. Denote that already used staircase by \(E_t(z)\).
The exact straight-path identity is
\[
 E_{t+1}(y,\mu)
 =E_t(3y,\mu)E_t(3y+\widehat\mu,\mu)
                         E_t(3y+2\widehat\mu,\mu).
 \tag{3}
\]
It holds for every complex coarse field, without a curvature bound.
Use the full original relative variables
\(U_t=E_t(z)\exp(iv_t\cdot\sigma/2)\) for \(t<k\); the terminal field
is not integrated here. Each real integrated link has its complete
principal domain \(|v_e|\le2\pi\). After the exact nested forest change,
fixed tree increments are zero and all original orbit Haar variables
remain. The gauge-invariant defect functions are independent of that
choice of representative.

Every staircase link uses at most one terminal coarse link. Thus a
four-link word has complete coarse coefficient majorant \(e^{12\rho}\)
at component radius \(\rho\), also when a coarse variable occurs more
than once. Retain every such occurrence and its actual support.
Filling each terminal cell met by an old fine footprint \(Y\) gives
\(|Y_{\rm filled}|\le L^4|Y|\). A marked root costs at most the same
factor \(L^4\). This accounts for every staircase coarse argument,
not merely the final word endpoints.

## 3. An actual complete global coefficient-energy calculation

For any starting plaquette or interlevel word, use \(f(z,v)\) for its
complete invariant defect \(3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W\)
after the preceding staircase substitution. At most four integrated
link occurrences enter it. If \(W_i\) is their actual set of distinct
integrated links, retain the exact full remainder
\[
 f(z,v)-f(z,0)-\left.\frac{d}{dt}f(z,tv)\right|_{t=0}
       =\int_0^1(1-t)\frac{d^2}{dt^2}f(z,tv)\,dt .
 \tag{4}
\]
Along a real link the full adjoint generator has operator norm
\(|v_e|\). Every undifferentiated real factor is unitary, and each
coarse coefficient is bounded before summing it. Two derivatives
of the complete ordered product have the separate majorant
\[
 3e^{12\rho}\left(\sum_{\rm occurrences}|v_e|\right)^2
            \le48e^{12\rho}\sum_{e\in W_i}|v_e|^2.
 \tag{5}
\]
The last inequality allows all four occurrences to coincide, including
on small quotients. Integrating (5) proves
\[
 \boxed{\quad
 \left|f(z,v)-f(z,0)
        -\left.\frac{d}{dt}f(z,tv)\right|_{t=0}\right|_{\rm env}
       \le24e^{12\rho}\sum_{e\in W_i}|v_e|^2 .
 \quad}                                                    \tag{6}
\]
This is global on the real principal domain. It does not substitute
a GOOD radius for \(v\). More explicitly, each coarse multiindex has
the same bound with 24 times its coefficient in the nonnegative
majorant \(\exp(\sum_{\rm occurrences}\sum_a |z_e^a|)\).
Summing these separate envelopes gives (6). Every ordered suffix
and every coarse coefficient remains.

For an interlevel word, (3) gives \(W(E(z))=I\) exactly. Its constant
term vanishes and its first derivative has zero adjoint trace.
Thus (6) bounds the **entire interlevel defect polynomial** without
subtraction. For a starting plaquette, only remainder (4) has this
property.

The opposite quadratic has six complete local monomials. Consequently
its quadratic gauge remainder at fine fermion radius \(h_{\rm fine}\)
has the positive coefficient-energy majorant
\[
 144h_{\rm fine}^2M_LK^2e^{12\rho}
                         \sum_{e\in W_i}|v_e|^2.            \tag{7}
\]
There are at most four distinct integrated links, so \(D_i+1\le13\)
in the scalar energy proof's coordinate convention. If this
gauge-coefficient bound is written with a numerator multiplied by
\(g^2\), then for \(0<g\le g_*\) its complete square-root moment is
at most
\[
 156g_*h_{\rm fine}\sqrt{M_L}K\,L^4P(w_R+1)
            e^{6\rho+1024aL^4(w_R+1)}.                     \tag{8}
\]
The constants pay all six local monomials, the actual integration
dimension, filled supports and marked roots. A prescribed positive
moment target gives an explicit positive upper bound on \(g_*\)
by dividing that target by the entire coefficient of \(g_*\) in (8).

**Equation (8) is a gauge-coefficient majorant, not membership of the
full fermion quadratic in the scalar theorem.** That theorem requires
independence of fine Grassmann variables. A direct application to
the complete term would be false. A separately proved extension of
its physical-exponential argument to the even Grassmann algebra
would be required. The current mixed Majorana theorem instead uses
its proved finite, coupling-independent global budget and keeps the
whole quadratic in the charged forest.

## 4. The full constant and linear terms cannot be omitted

The literal scalar energy envelope forces every coefficient to vanish
at \(v=0\). The starting-plaquette term fails even at a flat real
center with a positive complex coarse radius. Choose a nondegenerate
terminal plaquette with four distinct links, and vary one of those
coarse-link coordinates so its plaquette word is
\(\exp(iz\sigma_3/2)\). Then
\[
               f(z,0)=2-2\cos z,\qquad [z^2]f(z,0)=1.
 \tag{9}
\]
Its complete coarse coefficient norm at any \(\rho>0\) is at least
\(\rho^2\), while \(\lambda_i\sum_e|v_e|^2=0\). This is an exact
failure of the proposed envelope.

Subtracting only the constant is insufficient at a curved center:
a commuting plaquette angle \(0<\theta<\pi/2\), with a parallel
fine increment, has nonzero linear coefficient \(2\sin\theta\).
Both terms in (4) must remain. On the entire principal domain,
\[
 \left|f(z,0)+
       \left.\partial_t f(z,tv)\right|_{t=0}\right|_{\rm env}
                       \le(6+24\pi)e^{12\rho}.             \tag{10}
\]
The derivative costs at most \(3e^{12\rho}\) times the sum of at
most four complete principal angles. Its opposite Majorana
quadratic therefore has the finite ordinary rooted cap
\[
 6h_{\rm fine}^2M_LK^2(6+24\pi)L^4P(w_R+1)
                 e^{12\rho+aL^4(w_R+1)}.                   \tag{11}
\]
This cap has no inverse power of \(g\). All constant and linear
terms stay in this ordinary part with their exact signs. Their
presence does not repair an unrelated classical scalar compensation
divided by \(g^2\).

## 5. An actual stationary shift is a different norm

Equations (4)--(11) use the explicit coherent staircase and all real
relative variables. As an illustrative additive-coordinate comparison,
real vectors \(A\) and \(w\) satisfy only
\[
 \sum_e|A_e+w_e|^2
             \le2\sum_e|w_e|^2+2\sum_e|A_e|^2              \tag{12}
\]
The last term is not fine fluctuation energy. Equation (12) is not
an identity for the actual stationary change of SU(2) coordinates:
that change multiplies the stationary group displacement by the
fluctuation exponential, and the logarithm of the product includes
the full noncommuting Baker--Campbell--Hausdorff composition. Its
actual constant, linear cross terms, full coarse Taylor series and
every stationary support must remain. A bound for that multiplicative
composition, together with the actual stationary-map coefficient norm,
is still required; the illustrative real inequality (12) establishes
neither of them.

The interlevel defects also need not vanish at a stationary history
different from the coherent staircase. Calling its fluctuations GOOD
does not set these defects to zero. Neither a GOOD cutoff nor a
pointwise shifted-field estimate supplies the missing full-history
scalar precision, coefficient-energy composition or next-input
membership.

The valid new inputs are the all-compact reference with its exact
opposite term, the complete charged Majorana forest, and the global
coarse-coefficient envelope (6). The scalar and physical-normalization
conditions remain explicit. No criterion is closed by these failed
transfers or by the finite replay.
