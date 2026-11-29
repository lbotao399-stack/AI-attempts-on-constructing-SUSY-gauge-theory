# Physical three-slice current and cancellation of bulk kinetic factors

Put $V=N^3$, with $N\ge36$, $3\mid N$, $|m|\le1/2592$, and $\beta\ge1$. Let $\lambda_0=\int_{SU(2)}e^{-\beta(1-\operatorname{tr}_2 U/2)}dU$ be the original one-link Wilson eigenvalue for normalized Haar measure. For every separated time $s$ of the original physical transfer dictionary,
$$
c_2(s)\ \ge\ V^{-1}e^{-740NV}\lambda_0^{15(N-3)}
\ \ge\ V^{-1}e^{-740NV}
 \left(\frac{\beta^{-3/2}}{24\sqrt e}\right)^{15(N-3)}.                    \tag{1}
$$
At $\beta=4\log N/K_0$ with fixed $K_0>0$, the extensive exponent in (1) is $740N^4$. The residual logarithmic term is at most $15(N-3)[\log(24\sqrt e)+\tfrac32\log(4\log N/K_0)]$, in addition to $\log V$.

## Conditional link fluctuation

For the holonomy $q$ of one clover leaf, use its four unit-quaternion coordinates on $S^3$. Hold fixed all links except an edge opposite $x$ used once by exactly that leaf. Its spatial Wilson conditional density with respect to Haar is proportional to $e^{b n\cdot q}$, where $n$ is a unit four-vector and $0\le b\le4\beta$. Indeed each of the four spatial plaquette traces is a unit-norm linear functional of the active quaternion, including inverse link occurrences. Left/right multiplication by fixed holonomies and quaternion inversion are orthogonal. The additional two kinetic kernels at that middle link give $b\le6\beta$ after both neighboring slices are revealed.

For a unit imaginary quaternion coordinate $u\cdot q$ with $u\perp n$, its conditional mean vanishes by reflection. The sphere Laplacian of $(u\cdot q)^2$ is $2-8(u\cdot q)^2$, and $\nabla(n\cdot q)\cdot\nabla(u\cdot q)=-(n\cdot q)(u\cdot q)$. Integrating the weighted divergence on the sphere yields
$$
1=\mathbb E[(4+b\,n\cdot q)(u\cdot q)^2],
\qquad \mathbb E[(u\cdot q)^2]\ge(4+b)^{-1}.                            \tag{2}
$$
At least two orthonormal imaginary coordinates satisfy this orthogonality. The other three clover leaves give a fixed vector, and the active leaf contributes $-\operatorname{Im}q/2$ in the original color generators. On the two selected coordinates the fixed shifts can only increase the second moment. Including the original full-spin factor two gives a conditional lower bound $1/(4+b)$ for each spatial plane. The seven-site test in [the buffered calculation](buffered_current_overlap.md), with the spectator independent of this active link, therefore has relative overlap at least $1/(4+4\beta)$ on its single selected plane.

## Spatial gauge integration

Write $v$ for the original spatial plaquette weight on a slice. The following bound retains the torus seams:
$$
  \int v(U)^t dU\le\lambda_0^{2V-2},\qquad t\ge1.                      \tag{3}
$$
Select $2(N-1)N^2$ plaquettes of types $(1,2)$ and $(1,3)$ at first coordinate $0,\ldots,N-2$. On the first-coordinate seam select the $N^2-1$ plaquettes corresponding to any spanning tree in the transverse $(2,3)$ torus. In the first-coordinate zero plane select $N(N-1)$ type-$(2,3)$ plaquettes at second coordinate $0,\ldots,N-2$. On its second-coordinate seam select the $N-1$ type-$(2,3)$ plaquettes for third coordinates $0,\ldots,N-2$. The count is $2V-2$. All discarded weights are at most one.

In the first seam, the wrapping direction-1 variables occur at the two endpoints of each transverse tree edge, interspersed with fixed transverse links. Integrate leaf-to-root to produce $N^2-1$ factors $\lambda_0(t\beta)$. The remaining direction-1 wrap variable integrates to one. Next integrate the transverse links in descending first coordinate from $N-1$ to $1$. Each such integration removes its unique remaining selected $(1,i)$ plaquette. Within the plane at first coordinate zero, apply the same leaf integration to the second-direction wrap variables, then integrate direction-3 links in descending second coordinate from $N-1$ to $1$. Every selected weight integrates to $\lambda_0(t\beta)\le\lambda_0(\beta)$. This proves (3).

Let $K$ be the product of all $3V$ original spatial-link convolutions, and consider the unmarked integral
$$
 I=\int v(U)(Kv)(U)^2dU.                                                   \tag{4}
$$
The neighboring factors here are $v$, not square roots. All three layers are invariant under the same site gauge rotations. Fix a spanning tree on the middle layer. Recursive vertex rotations with fixed root send its $V-1$ tree links to the identity. For fixed middle tree variables the change of variables on every other middle and neighboring link preserves Haar, so the tree variables integrate to one. Restrict the remaining $8V+1$ links to identity balls of radius $r=(4\sqrt\beta)^{-1}$. Each of the $9V$ spatial plaquettes then costs at most $\beta(4r)^2/2=1/2$ in the action. Each of the $6V$ kinetic links costs at most $\beta(2r)^2/2=1/8$. Haar ball mass is at least $r^3/24$. The one-link half-angle substitution $u=\sin(\theta/2)$ gives
$$
 \lambda_0=\frac{16}{\pi}\int_0^1 u^2\sqrt{1-u^2}e^{-2\beta u^2}du
 \le\sqrt{2/\pi}\,\beta^{-3/2}\le\beta^{-3/2}.
$$
Using the ball of radius $1/\sqrt\beta$ also gives $\lambda_0\ge e^{-1/2}\beta^{-3/2}/24$. Thus
$$
 I\ge e^{-21V/4}(\lambda_0/1536)^{8V+1}\ge e^{-80V}\lambda_0^{8V+1}.   \tag{5}
$$
The same conditional count, gauge fixing and lower bound hold for $\int v(Kv^{1/2})^2$ since $v^{1/2}\ge v$.

## Source and two Cauchy inequalities

In the full physical test in [the complete-current theorem, equations (7)–(17)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md), multiply the first test vector by $v^{1/2}$. Its value is now $v^{1/2}(F_m^{\rm can})^{-1/2}|\mathrm{full}\rangle$, and its image under $KM_g$ is $(Kv)|\mathrm{full}\rangle$. Use this same function in both remaining tests. The complete electric cancellation uses only Haar integration by parts, the real scalar $Kv$, and the absence of the orthogonal direction in a magnetic clover. All four spinor outputs and both coherent source orders are those of the original theorem. Consequently its equation (10) becomes
$$
 \int 2v(Kv)^2\sum_{\substack{x,\ i<k,\ j\\
                  \text{spatial sites, planes, orthonormal colors}}}
 [F_{ik}^j(x)]^2 dU\ge \frac{3V}{4+6\beta} I.                            \tag{6}
$$
Apply (2) per term after the neighboring layers are revealed, summing the three color components before the conditional estimate. The same inequality holds relative to the unmarked integral with $Kv^{1/2}$ in place of $Kv$.

The squared norm of the modified first test is bounded by $e^{40V}\int v$. For the adjoint differential tests, $|D(Kv)|\le\beta Kv$ by the original bound $|DK(U,W)|\le\beta K(U,W)$ for the complete outgoing plus incoming derivative. Thus the coefficient bounds in equations (8)–(9) of the complete-current theorem apply with $Kv$ replacing $Kv^{1/2}$. Retain the pointwise factor $v^{1/2}Kv$ after $M_g^{-1}$. The sum of squared norms is bounded by $2^{24}V^2e^{120V}I$. In the magnetic inverse-convolution test of its equation (16), keep the squared norm of the starting scalar $v$. The bound becomes $2^{42}V^2\lambda_0^{3V}\int v^2$; the original proof uses a bounded $K^{-1/2}F_{ik}^j K$ on all links, so the changed starting function is in its asserted domain.

Let $S$ denote the sum of squared physical Hilbert–Schmidt norms of the complete two-step marks. The same two applications of Cauchy–Schwarz give
$$
 S\ge\frac{[3V/(4+6\beta)]^4 I^3}
 {2^{108} V^6 e^{160V}\lambda_0^{6V}
       (\int v^2)^2\int v}
 \ge e^{-500V}\lambda_0^{12V+12}.                                       \tag{7}
$$
Indeed (3) and (5) give the power $3(8V+1)-6V-3(2V-2)=12V+9$. Moreover $(4+6\beta)^{-4}\ge10^{-4}\lambda_0^{8/3}$ and $9+8/3\le12$. The constants follow from $\log V\le V$ and $2^{108}10^4<e^{85}$.

## Physical gauge trace and the inverse moment

Let $M$ denote the original sum of squared one-sided inverse-transfer Hilbert–Schmidt norms. Equation (19) of the complete-current theorem places the inverse exactly, with left factor $K^{1/2}$, middle differential expression (5) of that theorem, and right factors $K M_g$. The left factor contributes $\lambda_0^{3V}$ to the squared norm. The kernel of the other factors, including every derivative, has pointwise norm at most
$$
 2^{10}V e^{60V}v(U) K(U,W) v(W)^{1/2}.                                 \tag{8}
$$
This follows from the same product rule as the original equation (20), retaining $v$ and $K$ in $|Dv|\le4\beta v$, $|DK|\le\beta K$. The derivative of the complete fermion density is bounded by $48e^{40V}$, and the outer square root by $e^{20V}v(W)^{1/2}$.

Insert the orthogonal projection onto physical states on the input of this kernel. It is the normalized average of the unitary local gauge rotations $g$. Its squared Hilbert–Schmidt norm is a trace with one projection by idempotence. Expanding this trace for each row, bounding the Fock trace by its dimension times the two kernel norms (the gauge rotation on the Fock indices is unitary), leaves the scalar integral
$$
 \int dg\,dU\,dW\ v(U)^2 v(W) K(U,W)K(U,W^g),
 \qquad W^g_{xy}=g_xW_{xy}g_y^{-1}.                                     \tag{9}
$$
For fixed $U,W$ discard from $K(U,W^g)$ all factors outside a spatial spanning tree. Integrating each leaf rotation at fixed parent gives one $\lambda_0$ by Haar invariance. There are $V-1$ such rotations. Drop $v(W)\le1$ and integrate $W$ in $K(U,W)$ to get $\lambda_0^{3V}$. Use (3) for the $U$ integral. Including the norm of the left $K^{1/2}$ and four spinor outputs gives
$$
 M\le 2^{22}V^2 e^{120V}2^{6V}\lambda_0^{9V-3}
 \le e^{200V}\lambda_0^{9V-3}.                                          \tag{10}
$$

For the unmarked partition, the operator norm of $T=M_gKM_g$ is at most $e^{40V}\lambda_0^{3V}$. In $\operatorname{Tr}_{\rm phys}T$ the same gauge projection gives a single $K(U,U^g)$ with a Fock trace bounded by $2^{6V}e^{40V}v(U)$. Integrate the $V-1$ tree rotations, then apply (3). Hence
$$
 Z_N\le\|T\|^{N-1}\operatorname{Tr}_{\rm phys}T
 \le2^{6V}e^{40NV}\lambda_0^{3NV-3}.                                    \tag{11}
$$
The [original bilateral spectral inequality](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md) gives $VZ_N c_2(s)\ge S^{N-3}/M^{N-4}$. Substitution of (7), (10), and (11) proves (1) because
$$
 (12V+12)(N-3)-(9V-3)(N-4)-(3NV-3)=15(N-3).
$$
The remaining $N^4$ cost in (1) comes from the complete spatial Fock estimates repeated through the thermal powers. A floor of order $e^{-CN\log N}$ and a sign of the original Ward numerator remain unproved.

[Exact check](check_physical_current_floor.py) peels every selected spatial face in the stated order for periods $3,4,5,6,8,12,36$, and checks the eigenvalue exponents and scalar constants. The original complete-current and bilateral checkers passed all 389 and 118 assertions, respectively.
