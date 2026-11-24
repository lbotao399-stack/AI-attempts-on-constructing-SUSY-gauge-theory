# The complete signed source tensors at prescribed temporal holonomy

OpenAI Codex for Li Botao. In the [single-winding marginal](one_winding_positive_marginal.md) fix the whole temporal holonomy $H_0=h$ at one spatial site. Use the same original product-Haar disintegration and signed thermal Wilson–Majorana partition on a fixed torus of volume $V$, with $|m|\le1/2592$. For sufficiently small $g>0$, uniformly in every $h\in SU(2)$, write $Z_m(h)>0$ for the unnormalized signed vacuum on its fiber and $Z_{\rm abs}(h)$ for the corresponding absolute vacuum. For $2k$ original gluino rows let $F_k$ denote the comass of their unnormalized alternating complementary-minor tensor. Then
$$
 0\le\frac{Z_{\rm abs}(h)}{Z_m(h)}-1\le C_V g^6\min(g,|m|),
 \qquad
 \frac{\int_{H_0=h}e^{-S_W/g^2}F_k\,dH}{Z_m(h)}\le C_V
 \quad(0\le k\le 6V).                                             \tag{1}
$$
The second bound permits any bounded measurable spacetime spectator and gauge-dependent rows in the prescribed fiber, at the product of their uniform norms.

## Noncentral temporal angle

Suppose $|\sin\theta_0|\ge1/2$, where $\theta_0$ is the fundamental angle of $h$. Fix its unit imaginary quaternion direction $n$. For each of the three remaining torons decompose its imaginary vector into the component along $n$ and a two-vector $y_i$ perpendicular to $n$. Its real and parallel components are
$$
 \sqrt{1-|y_i|^2}(\cos\theta_i,\sin\theta_i).
$$
The Haar density on $|y_i|<1$ is exactly $d^2y_i\,d\theta_i/(2\pi^2)$. Indeed the induced metric on the two-vector has determinant $(1-|y_i|^2)^{-1}$ and the angular squared length is $1-|y_i|^2$, orthogonal to both other coordinates. The exceptional circle at the omitted boundary has Haar measure zero. The chord of the commutator with $h$ is $2|\sin\theta_0|\,|y_i|$. Thus the [tree action comparison](thermal_center_limit.md) bounds $S_W$ below by a constant times the three squared two-vectors and the squared chords of all $3V-3$ displacements. Integration gives at most $C_Vg^d$ for this complete pure gauge fiber, $d=9V-3$.

For the lower bound in the positive vacuum take $\theta_1$ near $\pi/3$, $\theta_2,\theta_3$ in fixed small intervals about zero, $|y_i|\le g$ and every displacement chord at most $g$. At $y_i=0$ and zero displacement the reference is flat, and its charged and neutral Wilson gaps are bounded below uniformly on this patch for all $h,m$, by the spatial twist and ordinary thermal gap in the marginal proof. The signed Pfaffian stays uniformly positive nearby, and every physical plaquette chord is at most $C_V g$. The three angles have volume bounded below, proving $I_+(h)\ge c_V g^d$ for the original positive part.

In the negative low-action patches of the [eight-mode argument](thermal_negative_weight.md) use $y$ for all $d$ normal coordinates. The proof there forces each of the three free Cartan angles into a set of total length at most $C_V|y|$: the charged small phases have sine at most $C_V|y|$ and cannot lie near $\pi$ in the given mass interval. The temporal angle is prescribed and gives no integration factor. At a negative Pfaffian the same four small singular pairs, including a pair at most $|m|$ by mass crossing, give $P_m^-\le C_V|y|^3\min(|y|,|m|)$. Hence
$$
 I_-(h)\le
 C_V\int_{\mathbb R^d}e^{-c_V|y|^2/g^2}|y|^6\min(|y|,|m|)\,dy
       +C_V|m|e^{-c_V'/g^2}
 \le C'_Vg^{d+6}\min(g,|m|).
$$
The exponential term uses compactness away from the low-action patches and the same mass crossing. Subtraction from the positive lower bound gives $Z_m(h)\ge c'_V g^d$. Every $F_k$ is bounded by a fixed-volume constant on the whole compact space, directly from its Pfaffian minors; the degree set is finite. Multiplying by the pure fiber upper bound proves both estimates in (1).

## Temporal angle near a center

For $|\sin\theta_0|\le1/2$ all flat fields have a common strictly positive thermal Wilson singular gap over these $h$ and all allowed $m$. Indeed a zero would require $m=0$, zero charged phases in all axes, and the time twist $2\theta_0=\pi$ modulo $2\pi$; the neutral sector always has a thermal gap. The compact family of flats and masses therefore has a neighborhood with a common gap and strictly positive Pfaffian. Its complement on the indicated fibers has action bounded below by a fixed positive constant, uniformly in $h,m$. On that neighborhood the compressed skew covariance on $2k$ unit rows gives $F_k\le C_V^k P_m$ by orthonormalizing their span and taking the square root of the determinant. On the remainder use bounded comass and an exponentially small gauge factor, including $C_V|m|$ for the negative vacuum by mass crossing. The [whole-group lower bound](one_winding_positive_marginal.md) gives $I_+(h)\ge c_Vg^{9V}$ in this region. The exponential bounds divided by this power prove (1) here as well. Conditioning additional distinct winding matrices changes the fiber geometry.
