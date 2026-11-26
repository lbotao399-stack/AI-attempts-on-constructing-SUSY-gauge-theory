# A signed Majorana susceptibility on the October Wilson lattices

Use the defining $SU(2)$ Wilson law on the cubic lattices and bare couplings of the October funded run at fixed physical period. Write $N$ for the lattice side and $\beta$ for the coefficient of the elementary plaquette defect $1-q_P$, with $q_P=\operatorname{tr}_{\mathbf 2}(U_P)/2$. Insert one adjoint Wilson–Majorana field of real bare mass $m_N\to0$ and the thermal time seam. At one specified spatial plaquette, on every time slice, change its stiffness from $\beta$ to $\beta+h$. Write $Z_{m_N}(h)$ for the resulting partition with the original Pfaffian orientation. Then

$$
\liminf_{N\to\infty}\frac{\beta^2}{N}
\left.\frac{d^2}{dh^2}\log Z_{m_N}(h)\right|_{h=0}
\ \ge\ \frac38.
$$

The derivative holds the mass and all other stiffnesses fixed. It measures the response to the same local spatial perturbation repeated in time. [Funded finite gauge law and running](selected_lattice_curvature.md) · [One-slice signed law](../wilson/signed_window/signed_spatial_curvature_law.md)

**Finite transfer.** Let $X$ be any bounded real gauge-invariant spatial multiplication on one slice. Write $K$ for the positive Wilson electric convolution and $vF_m$ for the product of the spatial Wilson weight and the canonical Majorana density. For $m>-1$ the middle occupation matrix obeys $B_m\ge(1+m)I$, so $vF_m$ is positive and invertible on each fixed lattice. In the representation with spatial factors on the outside, the transfer and the source are

$$
T=(vF_m)^{1/2}K(vF_m)^{1/2},\qquad
T(h)=e^{-hX/2}Te^{-hX/2},\qquad Z_m(h)=\operatorname{Tr}T(h)^N .
$$

The trace runs over the physical gauge and Fock space. Spatial gauge multiplication commutes with the Fock density. Cyclicity gives the same thermal trace, with the same scalar factors, as the representation $K^{1/2}vF_m K^{1/2}$. The trace-class positive operator $T$ is injective. Indeed the Wilson one-link kernel is a positive scalar times $\exp(\beta\chi_{\bf 2}/2)$, with $\chi_{\bf 2}$ the defining character. At every spin $j$ its character coefficient is strictly positive, since the $(2j)$th tensor power of the doublet contains spin $j$ and all tensor multiplicities are nonnegative. The product convolution is injective, its restriction to the gauge-invariant space is injective, and the spatial multiplication is invertible. [Transfer normalization and density](wilson_majorana_transfer_compression.md) · [Physical transfer spectrum](../wilson/signed_window/reflected_physical_ward_gram.md)

At a fixed $h$, put $X_c=X-\operatorname{Tr}(XT(h)^N)/Z_m(h)$. Differentiate the cyclic product of $N$ exponentials twice. There are $N$ same-slice insertions of $X^2$ and $N$ ordered insertions at each nonzero time difference. Subtracting the square of the first logarithmic derivative gives

$$
\frac{1}{N}\frac{d^2}{dh^2}\log Z_m(h)=
\frac{1}{Z_m(h)}\sum_{\substack{r=0,\ldots,N-1\\\mathrm{time\ offsets}}}
\big\|T(h)^{r/2}X_c T(h)^{(N-r)/2}\big\|_{\rm HS}^2
\ \ge\ \frac{\operatorname{Tr}(X_c^2 T(h)^N)}{Z_m(h)} .
$$

Here $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm. The $r=0$ term on the right is the one-slice variance in the positive physical thermal state. It is strictly positive whenever $X$ is nonconstant on a set of positive Haar measure in the physical gauge space. In fact $T(h)^{N/2}$ has dense range, so equality to zero would give $X_c=0$ on the entire physical space. For $X=1-q_P$ the constant wavefunction tensored with the occupied color singlet detects the nonconstant multiplication on two open sets of spatial configurations. This proof uses the signed partition through its physical transfer.

**Microscopic variance.** At fixed physical period the funded couplings obey $\beta/\log N\to11/(3\pi^2)$. The one-slice signed Maxwell argument applies here for every $m_N\to0$. More explicitly its auxiliary positive-mass pressure comparison needs $\beta\to\infty$ and $N\ge2\lceil(\log\beta)^2\rceil$. For a bounded tilted test the change in the stiffness comparison costs at most twice its uniform source bound per site. The tree-box Taylor errors are bounded by powers of $\log\beta$ times $\beta^{-1/2}$, the boundary cost per site tends to zero as $(\log\beta)/\lceil(\log\beta)^2\rceil$, and the finite-offset torus covariance converges as $N\to\infty$. All these conditions hold along the funded sequence. The two signed pressure secants thus give the same one-slice law there. The spatial mean bound $\beta\langle 1-q_P\rangle\to3/4$ gives $q_P\to1$ in probability in this slice. [Pressure hypotheses](../wilson/signed_window/physical_pfaffian_mass_pressure.md) · [Tilt and two secants](../wilson/signed_window/signed_spatial_curvature_law.md) · [Funded spatial mean](selected_lattice_curvature.md)

In the source's quaternion coordinates $U_P=q_P I-i\sigma_j v_P^j$, the vector $\sqrt{\beta}\,v_P$ converges in law to three independent centered real Gaussians of variance $1/2$. Denote this vector by $Y$. On $q_P>0$ one has $\beta(1-q_P)=|\sqrt{\beta}\,v_P|^2/(1+q_P)$. Since the probability of $q_P\le0$ tends to zero, the scaled defect converges in law to $|Y|^2/2$. If $X'$ is an independent copy of $X=1-q_P$ in the one-slice law, then $\beta^2\operatorname{Var}(X)=\tfrac12\mathbb E[(\beta X-\beta X')^2]$. The product laws converge weakly. The squared difference is continuous and nonnegative, so its lower limit is at least its limiting expectation. With the three color coordinates,

$$
\liminf_{N\to\infty}\beta^2\operatorname{Var}(X)
\ge \operatorname{Var}(|Y|^2/2)
=\tfrac14\cdot3\cdot2\left(\tfrac12\right)^2=\frac38 .
$$

For finitely many spatial plaquettes at fixed offsets, use real weights $c_P$ and replace $X$ by their weighted sum of defects. In one Maxwell color let $\Pi_{PQ}$ denote the curl-projection covariance of the oriented plaquettes $P,Q$ in the same rooted frame. The preceding product-law argument and the Gaussian fourth moment give

$$
\liminf_{N\to\infty}\frac{\beta^2}{N}
\left.\frac{d^2}{dh^2}\log Z_{m_N}(h)\right|_{h=0}
\ge \frac32\sum_{\substack{P,Q\\\mathrm{marked\ spatial\ plaquettes}}}
c_Pc_Q\,\Pi_{PQ}^2 .
$$

This estimate uses lower semicontinuity under the positive one-slice marginal. The isotropic running coupling and the renormalized Ward mass use different insertions. [Review](static_plaquette_response_review.md)

**A lower bound for every spatial profile.** The independent review supplies an explicit constant. Combine weights on repeated faces and count each positively oriented geometric face once. Since $\Pi$ is an orthogonal projection with $\Pi_{PP}=1/2$, the sum of $\Pi_{PQ}^2$ over all spacetime faces $Q$ equals $1/2$. The diagonal contributes $1/4$. If $P$ has spatial orientation $(i,j)$, the temporal orientations $(0,i)$ and $(0,j)$ have combined squared row mass

$$
\int_{[-\pi,\pi]^4}
  \frac{s_0(s_i+s_j)}{S^2}\,\frac{d^4 k}{(2\pi)^4}\ge\frac{2}{25},
\qquad s_i=|e^{ik_i}-1|^2,\qquad
S=\sum_{\substack{\alpha=0,1,2,3\\\mathrm{lattice\ axes}}}s_\alpha .
$$

This follows by Parseval from the symbol of the exact two-form projection. Under normalized momentum measure the $s_\alpha$ are independent with first two moments $2,6$. Under the probability weight $s_0s_i/4$, the mean of $S$ is $3+3+2+2=10$. Jensen's inequality for the inverse square gives the lower bound $4/10^2=1/25$ for each of the two integrals. Hence the sum of the off-diagonal squared entries in any spatial one-slice row is at most $1/4-2/25$. The inequality $2|c_Pc_Q|\le c_P^2+c_Q^2$ and symmetry give

$$
\liminf_{N\to\infty}\frac{\beta^2}{N}
\left.\frac{d^2}{dh^2}\log Z_{m_N}(h)\right|_{h=0}
\ge \frac3{25}\sum_{\substack{P\\\mathrm{marked\ spatial\ plaquettes}}}c_P^2.
$$

For each fixed finite spatial box this lower limit also bounds the smallest eigenvalue of the scaled response matrix, uniformly in $|m|\le\delta_N$ for any prescribed $\delta_N\to0$. Otherwise take a violating subsequence and unit coefficient vectors in that fixed box. Pass to a converging subsequence of the vectors. The joint scaled defects of the two independent slice copies converge in law along this mass subsequence. The squared difference of the two linear combinations converges in law with the limiting unit vector, and its expectation has the same lower bound by truncation. This contradicts the violation. In particular there exists a sequence of centered spatial box radii tending to infinity on which the least scaled response eigenvalue has lower limit at least $3/25$. To obtain it, choose strictly increasing cutoff thresholds for boxes of successive integer radii $j$, at which the lower bound $3/25-1/j$ holds thereafter and $N>4j$. Use radius $j$ until the next threshold. This last statement gives an existence result for the radii. [Fourier calculation and fixed-profile review](static_plaquette_response_review.md)

**An exact finite gauge tuning with variable Majorana mass.** On every fixed cubic lattice of side $N\ge3$, retain the same spatial plaquette on all time slices and write $X=1-q_P$. For every $m>-1$, its normalized expectation $\langle X\rangle_{m,h}$ is a strictly decreasing real-analytic bijection of the real stiffness change $h$ onto $(0,2)$. The unique solution for $h$ is jointly real analytic in the bare mass and the prescribed mean in $(0,2)$.

Indeed the oriented finite Grassmann integral is polynomial in $m$ and entire in $h$ by boundedness of $X$ and compactness of the link configurations. The positive transfer gives $Z_m(h)>0$ throughout the stated real domain. Translation by one time step gives $\langle X\rangle_{m,h}=-N^{-1}\partial_h\log Z_m(h)$. Its derivative in $h$ is strictly negative by the variance estimate. Both extreme values $0,2$ lie in the essential range of the spatial multiplication. Taking all links to identity realizes $q_P=1$, and taking one link of the face to $-I$ with the others at identity realizes $q_P=-1$. The gauge-invariant open neighborhoods used below have positive product Haar measure.

For $\sigma\in\{-1,1\}$ write $M=\max_U\sigma X(U)$. Fix $\epsilon>0$. A normalized gauge wavefunction supported on $\sigma X>M-\epsilon$, tensored with the filled color singlet, gives a physical vector $\psi$ with $\langle\psi,T\psi\rangle>0$. At $s>0$ evaluate the Rayleigh quotient of $T(-\sigma s)$ at the unit vector parallel to $e^{-s\sigma X/2}\psi$. The trace of its $N$th power dominates the $N$th power of this quotient. The Schatten norm gives the other inequality:

$$
e^{Ns(M-\epsilon)}\langle\psi,T\psi\rangle^N
\le Z_m(-\sigma s)\le e^{NsM} Z_m(0).
$$

Consequently $(Ns)^{-1}\log Z_m(-\sigma s)\to M$. The derivative of the convex function $N^{-1}\log Z_m(-\sigma s)$ is $\sigma\langle X\rangle_{m,-\sigma s}$ and is bounded above by $M$. It is at least the secant from zero, whose limit is $M$. The means therefore tend to $0$ as $h\to+\infty$ and to $2$ as $h\to-\infty$. The real-analytic implicit function theorem at each root, followed by uniqueness on overlaps, gives the asserted joint inverse. If the marked spatial stiffness is required to stay positive, then $h>-\beta$ and the exact target interval is $(0,\langle X\rangle_{m,-\beta})$. The temporal stiffness always keeps its original value. [Independent inverse review](static_plaquette_inverse_review.md)

**Tuning the three homogeneous spatial stiffnesses.** The same finite, interacting measure admits a translation-invariant gauge tuning. Let $V_s=N^3$ be the spatial site count. For each spatial plane orientation $ij\in\{12,13,23\}$ let $E_{ij}$ be the sum of the defects $1-q_{ij}$ over that slice. Add the same real increment $h_{ij}$ to all stiffnesses in that orientation on every time slice. For fixed positive temporal stiffnesses and $m>-1$, the three normalized means give a real-analytic bijection

$$
(h_{12},h_{13},h_{23})\longmapsto
\left(\frac{\langle E_{12}\rangle}{V_s},
      \frac{\langle E_{13}\rangle}{V_s},
      \frac{\langle E_{23}\rangle}{V_s}\right)
\quad\text{from }\mathbb R^3\text{ onto }(0,2)^3.
$$

The inverse is jointly real analytic in the three targets and $m$. Here the increments and means are indexed by plane orientations. The dot below denotes their ordinary three-coordinate pairing.

Every corner of $[0,2]^3$ occurs among the spatial configurations. Give each spatial direction one constant $SU(2)$ link. A plaquette is then a group commutator. For the all-zero corner use identity links. To obtain one orientation of value $2$, assign its two directions distinct quaternion units $i\sigma_1,i\sigma_2$ and give the third direction the identity. For two orientations of value $2$, give their common direction $i\sigma_1$ and both other directions $i\sigma_2$. For the all-$2$ corner use the three distinct quaternion units. Equal or commuting links have commutator $I$, and anticommuting links have commutator $-I$. These constant configurations respect all spatial periods.

Write $P(h)=\log Z_m(h)/(NV_s)$. For each real vector of coefficient changes the second directional derivative has the transfer formula above with the corresponding linear combination of $E_{ij}$. For a nonzero vector this multiplication has different values at two corners, hence strictly positive variance. Thus the Hessian of $P$ is positive definite everywhere. Each normalized mean lies strictly between its two endpoints by faithfulness of the one-slice state. Let $y\in(0,2)^3$ be prescribed. At each corner $c$ choose a unit physical vector $\psi_c$ supported where all three components of $E/V_s$ differ from $c$ by less than $\epsilon$. The trial proportional to $e^{h\cdot E/2}\psi_c$ gives

$$
\begin{aligned}
P(h)+h\cdot y
&\ge \max_{c\in\{0,2\}^3}h\cdot(y-c)-\epsilon\|h\|_1
    +\min_{c\in\{0,2\}^3}\frac{\log\langle\psi_c,T\psi_c\rangle}{V_s}\\
&\ge \left[\min_{ij\in\{12,13,23\}}\{y_{ij},2-y_{ij}\}-\epsilon\right]\|h\|_1
    +\min_{c\in\{0,2\}^3}\frac{\log\langle\psi_c,T\psi_c\rangle}{V_s}.
\end{aligned}
$$

Taking $\epsilon$ smaller than the displayed minimum makes the function coercive. Its unique minimizer solves $-\nabla P(h)=y$. Analyticity of the finite partition and invertibility of the Hessian give the joint analytic inverse. In a neighborhood of the original means the recovered spatial stiffnesses stay positive. The cube statement permits arbitrary real spatial stiffnesses throughout. [Independent review](static_plaquette_inverse_review.md)
