# A common energy restriction in signed thermal units

Li Botao (operator), OpenAI Codex, Wilson–Majorana B08-wilson, [Issue 15][issue], [input b22fcc75][input]. Keep $3\mid N$, $N\ge36$, $V=N^4$, $\beta=4\log N$, and the entire original mass cap $|m|\le a=1/2592$. Let $P$ be the original determinant of the two integrated mixing and supercurrent columns in signed thermal units. Multiply each one-history row independently by the same function $\Phi(E/V)$ of the total Wilson plaquette deficit $E$. Take $0\le\Phi\le1$, equal to one up to $3/2$ and zero from $31/20$ onwards. Write $P_\Phi$ for the resulting determinant in the same units, retaining the original signed partition $Z_m$. Then
$$
 |P-P_\Phi|<2^{-3V/2},\qquad
 |P-P_\Phi|_{N=36}<2^{-2519424}.                                      \tag{1}
$$
The identical estimate holds for the Ward denominator. The support selects at most one member of each [common center orbit](ward_center_all_origins.md) simultaneously at every source position and time origin.

## A signed thermal lower bound from the spatial determinant

Let $Z_{\rm g}$ denote the pure Wilson partition at exactly the same physical stiffness, Haar normalization and gauge boundary conditions. For $m>-1$ let $B_m=(4+m)I-H$ be the canonical spatial matrix on $6N^3$ one-particle components, where $H$ is half the sum of the six directed spatial covariant shifts. Write $B_m(I)$ for its flat-link value with periodic spatial boundary. At every finite period in the stated family,
$$
 Z_m \ \ge\ [\det B_m(I)]^N Z_{\rm g}.                                \tag{2}
$$
For a comparison mass $M>m$, use the [original thermal Fock density][thermal]. Between its mass-independent pairing factors the ratio of the two diagonal occupation weights is the product of the factors $(b_i+m)/(b_i+M)$ over unoccupied spatial modes, with $b_i$ the eigenvalues of $B_0$. Each lies in $(0,1]$. Thus the ratio is bounded below by the all-unoccupied product $\det B_m(U)/\det B_M(U)$. These are inequalities on the full Fock space. The common positive transfer congruence, eigenvalue min–max and the thermal trace of the $N$th powers preserve a uniform scalar lower bound with its $N$th power. Bound $\det B_M(U)\le(7+M)^{6N^3}$. The normalized Pfaffian is monic of degree $6V$ in $M$ at each field, so $Z_M/(7+M)^{6V}\to Z_{\rm g}$. It remains to minimize the numerator on a spatial slice.

The spectral radius of $H$ is at most three. Expand the logarithm of $B_m$ in its norm-convergent series about $(4+m)I$. Every closed hop path in $\operatorname{tr}H^j$ has a positive hopping weight and a unitary spatial transport, whose real trace is at most its trace at flat links. The trace is real after the paths are summed. The coefficient of every positive power in the logarithm is negative, so $\log\det B_m(U)\ge\log\det B_m(I)$. This proves (2), without dropping any occupied state or changing the physical temporal seam.

For an explicit floor on the whole cap take $b=4-a$. In units of the spatial dimension the flat traces of $H,H^2,H^3,H^4$ are $0,3/2,0,45/8$, respectively. At periodic momenta the scalar symbol is the sum of three cosines. Single-axis second and fourth moments are $1/2,3/8$ and the remaining fourth-order terms pair distinct axes; all periods exceed four. For $j\ge4$ bound the absolute normalized trace of $H^j$ by $3^{j-4}(45/8)$. Therefore
$$
 (6N^3)^{-1}\log\det B_m(I)
 \ \ge\ \log b-\frac{3}{4b^2}-\frac{45}{32b^4(1-3/b)} .                 \tag{3}
$$

## Paying for the total action

Write $p_a$ for the positive Pfaffian at **positive** mass $a$. The squared Hilbert–Schmidt norm of the full physical Wilson matrix at $a$, divided by $12V$, is exactly $(4+a)^2+4$. The mass diagonal and the eight neighboring site blocks are disjoint. Each forward/backward spin projector has half the spin rank, the adjoint link is orthogonal, and the thermal seam changes only a sign. The arithmetic–geometric mean on squared singular values gives $p_a\le[(4+a)^2+4]^{3V}$. By (2) and (3),
$$
 \frac{p_a(U)Z_{\rm g}}{Z_m}\le
 \left[
 \left(\frac{(4+a)^2+4}{b^2}\right)^3
 \exp\!\left(6\left[\frac{3}{4b^2}+\frac{45}{32b^4(1-3/b)}\right]\right)
 \right]^V .                                                            \tag{4}
$$
For the pure gauge expectation let $E_i$ be the sum of deficits of the three plaquette orientations containing axis $i$. Each plaquette appears twice among the four $E_i$. Hölder's inequality with exponent four bounds $\mathbb E_{\rm g}\exp(\beta E/3)$ by the geometric mean over axes of $\mathbb E_{\rm g}\exp(2\beta E_i/3)$. In the pure theory each axis can serve as time. The [temporal plaquette convolution estimate, eq. (4)][tilt] bounds each factor by $3^{9V/2}$, with $3V$ selected faces. Thus
$$
 \Pr_{\rm g}\{E\ge3V/2\}\le 3^{9V/2}N^{-2V}.                           \tag{5}
$$
Only the pure gauge integral has been rotated.

Every unit $2j$-row cofactor in the signed theory is bounded by $a^{-j}p_a$ throughout the cap. Indeed $D_a^\dagger D_a-D_m^\dagger D_m=(a-m)(2W+a+m)\succeq0$ for the covariant Wilson Laplacian $W$, and the singular floor at $+a$ is $a$. The full unrestricted integral of $p_a$ divided by $Z_m$ is at most $[(1+a)/(1-a)]^{6V}$ by the [Fock mass comparison][thermal]. In the product of one tail bound from (4)–(5) and this unrestricted bound, the factor per site is strictly below $2^{-8/5}$. To verify it use $N\ge36$, raise to the tenth power and bound $e^x\le(1-x/128)^{-128}$ for the positive exponent $x$ in (4). The resulting rational number is less than $2^{-16}$. [Exact check](verify_ward_center_clocks.py)

The coefficient sum of a complete physical clover row is at most $2304N^3$ in unit two-row cofactors. Expanding the difference of the two products in the determinant costs four tail-times-unrestricted products. Its prefactor is at most $4(2304N^3/a)^2<2^{V/10}$ since $(2\cdot2304/a)^2<2^{48}$ and $48+6N<V/10$. This proves (1) with both original signs, the two independent histories and the full clover. [Physical row normalization](ward_center_slabs.md)

## The surviving representative and global supersymmetry ghosts

Every nonidentity even-period mask reverses exactly $6N^3$ times the number of clocks on its two active blocks in plaquettes. The spatial contribution per clock is three whole slices or zero. The temporal tags on a clock are its own tag on two slice-equivalents and its successor's on one; periodic summation gives the same count as for spatial faces. Thus the flipped face count is at least $20V/7$.

At odd period the compressed mask acts by two independent dual two-bit values on slots one and two, their sum on slot three, and zero on slot zero. A nonidentity mask activates at least two blocks. On an active block of length $l$, each spatial orientation supplies exactly $2lN^3/3$ reversed faces because the three neighboring color differences on the mod-three cycle are precisely its three nonzero two-bit values. The purely internal temporal intervals contribute at least $3\lfloor2(l-1)/3\rfloor N^3$. The total there is at least $(4l-4)N^3$. Two such blocks give at least $(8\lfloor N/4\rfloor-8)N^3\ge8V/5$ since $N\ge39$ is odd and divisible by three.

Writing $n_g$ for this count in either parity, the energy change under the flip is twice the sum of the half-traces on its changed faces. Hence $E_g-E\ge2(n_g-E)$. A history with $E\le31V/20$ has $E_g\ge 2n_g-E\ge33V/20$ for every nonidentity mask. This proves the support claim in (1). The restriction can still include singular Wilson matrices.

Take $\Phi$ twice continuously differentiable, interpolating between its plateaus with the quintic used in the [original rigid-spinor Ward calculation][ghost]. Both $\Phi'$ and $\Phi''$ are bounded independently of $N$. Use the original two commuting spinor ghosts $\xi,\eta$ and their ordered odd variations $Q_\xi,Q_\eta$, including the temporal seam. The differentiated cutoff terms are exactly
$$
 Q_\xi\Phi=\Phi' Q_\xi E/V,\qquad
 Q_\eta Q_\xi\Phi=\Phi''(Q_\eta E)(Q_\xi E)/V^2+\Phi'Q_\eta Q_\xi E/V .
$$
Derivatives are evaluated at $E/V$. Each total-energy derivative is a sum of the ordinary variations of the $6V$ original plaquettes. Each first variation has one gluino. The second has zero or two, with the original order and physical spinor scaling. For any fixed-degree test with polynomially bounded coefficient sum and row norms, each term is therefore bounded by a polynomial in $N$ times a fixed-degree cofactor. All terms displayed are supported on $E\ge3V/2$. Equations (4)–(5) give, uniformly in the entire bare cap, an absolute integrated bound in signed-vacuum units of a polynomial times $2^{-8V/5}$ for **either order**, hence at most $2^{-3V/2}$ for sufficiently large required $N$. The same argument applies to a bounded number of polynomially normalized physical insertions supported in that tail. This controls the new cutoff terms in the rigid-ghost Ward identity. The signed bulk supersymmetry breaking and closure on the continuum observables remain to be bounded.

On the even archived periods the recorded energies are below $V/3$. Whenever the underlying normalized field has $E<V/3$, each of the three other lifts has relative Wilson weight below $N^{-20V}$. Its divided row magnitude on these positive-Pfaffian checkpoints is at most $105\cdot2304N^3$ by the common spatial inverse floor, which is invariant under all flips. Therefore Wilson-weighted orbit completion changes any recorded row by at most $6\cdot105\cdot2304N^3 N^{-20V}$ and the equally weighted empirical determinant by less than $2^{-V}$. The energy premise here uses the printed action as a diagnostic; the [archive replay](verify_ward_product_sampling.py) checks the printed values, not the binary gauge links. With the action cancelled, the same orbit's six rows sum exactly to zero. The [two matched flux fields][flux] have opposite full-origin numerators and the identical action $E=2V(1-\cos(2\pi/N^2))<4\pi^2<3V/2$. Both lie on the plateau $\Phi=1$, with positive Pfaffians and strict signs persisting in neighborhoods. Thus even an exact energy histogram on this plateau leaves a signed conditional current to be integrated. The imbalance of these currents under the equilibrium measure remains open.

[Separate internal Codex mathematical review](ward_sampling_moment_review.md)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b22fcc75c728668bb62304cb6fb3354fb5084cec
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[ghost]: susy_cutoff_boundary.md
[flux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_matched_flux_orbits.md
