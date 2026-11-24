# A one-edge obstruction to the next compact scalar input

Human operator Li Botao. OpenAI Codex. Use the physical first averaged Wilson–Majorana block on a coarse periodic $6^4$ torus. Its finer torus has side 18, and it permits another side-three block. Use ordinary thermal fermions, any bare $|m|\le1/2592$, and zero retained and original Grassmann fields. Let $\rho(V)>0$ be the actual first-output scalar density with respect to coarse Haar measure, at coupling $g$. On this torus the full-compact cap and fixed-radius GOOD condition of the [interacting input, §3](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md) cannot both hold for the next scalar with the prescribed $S_1$ or $S_1^+$ reference and the 21 anchored curvature representatives. This includes an arbitrary positive choice of next stiffness. It is an obstruction to this particular choice of reference and class.

## An exact inequality on the two compact configurations

Take $V^+$ equal to the identity on every link, and $V^-$ identical except for one boundary-crossing, nonforest edge with value $-I$. At every fixed fine field the only changed factor in $\rho$ is the numerator of its outgoing 81-path gauge kernel. If $M$ is the arithmetic mean of the 81 fundamental transports on that edge, $u=\operatorname{tr}M/2$ is real and lies in $[-1,1]$. In the normalization $t=4/g^2$ the ratio of the two numerators is $e^{-2tu}$. The Haar denominator depends only on the fine field. The first lifted fine Pfaffian is positive on the stated mass interval by the complete one-step gap, oriented from positive mass; $Q$ also depends only on the fine field. Averaging the ratio under the positive conditional law at $V^+$ gives the exact inequalities

$$
-8/g^2\le\log\rho(V^-)-\log\rho(V^+)\le8/g^2 .                     \tag{1}
$$

The vacuum factor is retained and cancels in this particular difference. [Normalized kernel](../../stage40_20261124/compact/averaged_compact_coercivity.md) · [First lifted measure](../wilson/mass_root/one_step_mass.md)

Exactly six distinct coarse plaquettes at $V^-$ have value $-I$. All others equal $I$. The covariant plaquette curvature proportional to $W-W^{-1}$ vanishes on both configurations, so all 21 [anchored gauge terms](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md) have the same value zero. All terms containing an external fermion or source vanish here. Both the [ordered reference, (8)](../../stage35_followup_20261124/compact/loop_reference_realization.md) and the [positive reference, (8)](../../stage40_20261124/reference/positive_compact_reference.md) have zero bilinear curvature contribution on these fields. Their remaining term is $2(1-\operatorname{tr}W/2)^2$ per plaquette. Hence for either reference

$$
S_1(V^-)-S_1(V^+)=6\cdot2(1-(-1))^2=48 .                           \tag{2}
$$

If the next reference coefficient is $g^{-2}$ itself, the residual log density after restoring the reference and subtracting the running rows changes by at least $40/g^2$ between these two fields. This conclusion at equal stiffness requires no saddle expansion.

## Changing the stiffness cannot meet both input conditions

Write $s(g)$ for an arbitrary coefficient in front of the next positive or ordered reference in the action. Allow any vacuum coefficient and any coefficients of the 21 existing curvature polynomials, possibly depending on $g$ and on the anchor. Let $R$ be the residual log density. On the fixed torus a uniform global rooted cap implies $|R(V^-)-R(V^+)|\le 2\cdot6^4 B_V$ by summing the local suprema. In particular (1)–(2) require

$$
48s(g)\le8/g^2+2\cdot6^4 B_V.                                      \tag{3}
$$

Conversely the fixed nonzero radius of the GOOD Taylor bound implies a uniform bound on the Hessian of $R$ at identity on each of two fixed transverse test waves. If the norm is formulated only in nonforest fine slots, set the next retained background to identity and transform the tests to that tree gauge with their root transformations fixed to identity. Each tree transport is a finite product analytic in the wave amplitude. The transformed nonforest slots lie inside the fixed GOOD chart in a disk about zero with radius independent of $g$. Gauge invariance of the scalar gives the same restricted Hessian. Summing its per-anchor Cauchy bounds on the fixed torus costs only a fixed constant.

Use one Pauli color on direction-2 links, varying only with coordinate 1. Take opposite Fourier waves of momenta $k,-k$, normalized to squared link norm one, and write $h=2-2\cos k$. Equivalently polarize real cosine and sine tests. Only plaquette plane $12$ has a nonzero first-order curl. The constant-direction pairing of an anchored curvature-square representative is a constant times $h$, since $|e^{ik}-1|^2=h$. The phases of the two waves cancel at every anchor: its possibly nonconstant coefficient contributes the same spatial average for both tests. All other curvature pairs vanish in the Hessian. Denote the resulting total coefficient divided by $h$ by $c(g)$, with its sign in the action.

At fixed finite volume the [stationary formula, (6)](../stationary_response/one_loop_response.md) gives the negative Hessian of $\log\rho$ at identity as $g^{-2}H_1$ plus a bounded term, uniformly on the stated mass interval. In fact the classical stationary Hessian is the Schur complement of the fine Wilson curl and the 81-path mean-square kernel; the first variation of the stationary fine field performs the minimization of that quadratic. This is the prescribed free $H_1$. The one-loop determinants and source-free Haar terms have bounded second derivatives on this fixed torus by their gaps, and the complete second-derivative error tends to zero. This is the finite-torus saddle itself, with its winding terms. The [axis calculation](../history_scalar/layered_ordered_reference.md) gives the value of $H_1$ on each test as $h K_1(k)$ with $K_1(k)=(1+23h/27)^{-1}$. Both next reference Hessians have the same value.

Thus at $k=\pi/3$ and $k=\pi$ the required Hessian bound gives

$$
\left|(g^{-2}-s(g))K_1(k)-c(g)\right|\le C,
\qquad K_1(\pi/3)=27/50,\quad K_1(\pi)=27/119,                     \tag{4}
$$

with $C$ independent of $g$. Subtraction eliminates the entire local gauge coefficient and yields $|s(g)-g^{-2}|\le 2C/(27/50-27/119)$. Substitution in (3) would require $40/g^2$ to remain bounded as $g\downarrow0$. This contradiction persists for signed masses depending on $g$ in the stated interval, including the first-step thermal root whenever it belongs to that interval.

The obstruction is already in the scalar body of the complete physical density. The two-block compact bound, the uniform compact theorem on its stated class of inputs, and the individual C12 and C13 statements keep their scopes. Applying a next-step theorem to the physical output requires accommodating an additional coarse-field-dependent action of order $g^{-2}$ on rough fields, or controlling those fields in a norm that integrates their actual suppression. Merely increasing the fixed cap, changing the 21 coefficients, or changing the single stiffness does not resolve (1)–(4).
