# Rotation invariance of the separated vacuum for simple color

## 1. Setting

Assume [Translations](simple_translations.md) and [Charges](simple_charges.md), including their hypotheses on the selected four-space functional. Write $\Pi(u)$ for the finite representation on the local field labels **including** the identity as in Translations section 5. We prove
$$
       \omega_\infty\left(\prod_j(\Pi(u)O_j)(u x_j)\right)
                  =\omega_\infty\left(\prod_j O_j(x_j)\right)
      \qquad(u\in\operatorname{Spin}(4),\ x_i\ne x_j).                \tag{1}
$$
This implies the spatial unitary action on the reflection Hilbert space and the Euclidean covariance of the distributions on all separated open sets. No claim about a prescribed extension on the diagonals follows solely from (1).

We use [Rotations sections 1–4](../overlap_rotations_dec26.md), with its [scope review](../overlap_rotations_scope_review_dec26.md), at the parent revision in Start. Here the cone and the local translation and rotation actions are already known on all separated words. We only have to use the harmonic and boost argument of that paper on the **fixed** current multiplet, whose low-weight representation was identified in [Trace](simple_trace.md) and Translations section 3. We detail the application because imposing covariance at this step would assume (1).

Denote reflection with oriented coordinate axis $a$ by $\mathcal R_a$. The reflection sends the centered stress tensor to the reflected tensor on its two indices. Indeed reflecting its constant shell gives the translated action in the reflected direction by (1) of Translations and order reversal with an even current. The difference has zero flux and is zero by the two uniqueness tests in Flux section 4. Thus reflection of (2) of Translations implements conjugation of the rotation matrix by the coordinate reflection. It intertwines the $\Sigma$ actions antilinearly, hence the integrated actions too. On even words two axis reflections commute and their product is the corresponding rotation by $\pi$ on the arguments and indices. This can be checked on the bare fields. Reversing the order twice restores the product, and the product on a spinor is a lift of the sign change on these two axes, with either choice of overall sign having the same action on an even word. The color arguments are spectators. The scalar subtractions are equivariant and the finite rotation lift on the labels agrees by Translations (14).

## 2. Two-point functions of the current multiplet

Use the component space $V$ of $\mathfrak M$ without derivatives and $V_b$ the six bilinears in it. In this centered multiplet the rotations act by the usual index representations with no scalar correction by Translations section 3. Put $G_{AB}(x)=\omega_\infty(A(0)B(x))$, $A,B\in V$, and define
$$
     (uG)_{AB}(x)=G_{\Pi(u)^{-1}A,\,\Pi(u)^{-1}B}(u^{-1}x),
     \qquad N=G-\int uG\,du
$$
with normalized Haar measure. We verify the inputs to Proposition 1 of Rotations.

**Angular restriction.** The cone of Charges in each oriented direction gives the analytic continuation to $\delta_a(z)>0$,
$$
         \delta_a(z)=\operatorname{Re}(z\cdot a)
                                      -|\operatorname{Im}z_{\perp a}|,
 \qquad |G_{AB}(z)|\le C_\epsilon\max(1,\delta_a(z)^{-w_A-w_B-\epsilon}).
$$
Indeed take the spectral pairing with heat factors on the two fields. The norm factors follow from [Sign (1)](simple_smooth.md) at the positive real separation $\delta_a$. The intersections are convex with real interiors when nonempty, and the continuations agree there. For a complex rotation through $\alpha+i\beta$ in a coordinate plane, the maximum of the eight $\delta_a$ is at least $\varrho e^{-|\beta|}/\sqrt2$ where $\varrho$ is the length of the original projection to that plane, by rotating its two real components. Shifting the angle contour gives no modes above $w_A+w_B$ in absolute value, also by continuity at a vanishing projection. In a spherical harmonic of degree $j$ the sum of the six squared angular derivative norms is $j(j+2)$ times its squared norm. The projections commute with those derivatives. Thus $j(j+2)\le 6(w_A+w_B)^2$ for each nonzero projected function. In particular the entire angular calculation, including all the indices, is in one finite-dimensional space. We will use no analyticity of $G$ at zero.

**Small-scale input.** For every compact smooth $\eta$ on $(0,1/2)$ and $A,B\in V_b$,
$$
       \left|\int_0^\infty\eta(s/r) N_{AB}(s\widehat x)\frac{ds}s\right|
                     \le C_{\eta,\epsilon}r^{-6+14/5-\epsilon}
                             \quad(0<r\le1,\ |\widehat x|=1).        \tag{2}
$$
Here one needs a rate stronger than just the approach of normalized local shapes to free values. For a generator $X$ of the simultaneous action, its expectation on two small smeared bilinears is the insertion of the **fixed** rotation shell in Translations (2) around both of them. The shell is centered and away from their shrinking supports. For fixed scaled shapes of size $r$ at distance at least $c r$, the mixed estimate in [Short distances section 2](simple_short_distance.md) gives
$$
       C_\epsilon r^{\,2+14/5-\epsilon}.
$$
Indeed the normalized within-cell pair with its scalar removed has the gain $P_q^C M_{0,q}^{-14/5}$ in covariance with the shell. The removed scalar multiplies the zero mean of the shell. The same gain follows for contributions with multiple cells by the distinguished-cell weight there, retaining a fixed margin to the shell. Each bilinear costs $C_\epsilon M_{0,q}^{-1+\epsilon}$ by Columns. As in Sign section 2 these estimates hold also at noninterior levels, since only the joined arrays and the reflected bound are used. If $a_{q+1}<r\le a_q$, separation in units of $a_q$ and the profile norms lose only powers of $L_{q+1}$, paid by $P_q^C$ and the small power. By partition and Fourier expansion on separated compact sets the estimate holds for a joint smooth test supported there. In scaled variables take a smooth compact function of the first point of integral one, times $\eta(|y|)|y|^{-4}Y(y/|y|)$ on the difference, with $Y$ a spherical harmonic. Using translation invariance and dividing by $r^8$ proves (2) with $XG$ and this angular pairing. For $N$ use the inverse of the total rotation Casimir on the noninvariant subspace, a fixed matrix, as in Rotations (8). Only finitely many harmonic tests are needed, giving (2).

**Highest boost.** We recall the rest of the argument and identify the group-independent steps. The angular space includes only integer $j_1+j_2$ in $\operatorname{Spin}(4)$ types $(j_1,j_2)$ because the two fields have the same parity. If $N\ne0$, the largest such sum $K$ on its generated subspace is at least four. Indeed $N$ is invariant under proper signed permutations by Translations (14). Their spin lift has no fixed vector at sums one, two or three. A direct character test is given below. In this step summing two field indices without the angular action would be insufficient.

Extend the finite representation to complex angles. Take a real Lorentz boost $\Lambda_\beta$ through imaginary time-space angle in direction $n$, in the convention in which $p_\pm=E\pm n\cdot\mathbf p$ are scaled by $e^{\mp\beta}$. The formula for the transformed two-point function is its actual complex evaluation on the positive-time tube. The connected real Lorentz group preserves that tube, so this follows from local analytic continuation as in Rotations Lemma 2. Antilinear reflection commutes with these boosts since it reverses the time-space generator and conjugates $i$. Therefore the spectral matrix of $(\Lambda_\beta G)_{\mathcal R A,B}$ is positive, obtained by the Lorentz change of the cone measure and the inverse linear maps on its two entries.

For some direction $n$, $\widehat G=\lim_{\beta\to\infty}e^{-K\beta}\Lambda_\beta G\ne0$. This uses the extremal vector in $(j_1,j_2)$ at $K$. Its projection onto each of the spatial spins $J=|j_1-j_2|,\ldots,j_1+j_2$ is nonzero. In fact the squared Clebsch–Gordan coefficient of the extremal pair $m_1=j_1,m_2=-j_2$ is
$$
         \frac{(2J+1)(2j_1)!(2j_2)!}
               {(j_1+j_2-J)!(j_1+j_2+J+1)!}.
$$
Their multiplicities are one. Thus varying the direction separates all entries of a nonzero highest type. The positive matrix measures have uniformly bounded integrals with $e^{-tE}$ for each $t>0$ by the finite boost expansion at $te_4$. Bounds at $t/2$ give tightness after weighting at $t$. Hence the limit still has a positive cone measure $\widehat\rho$. It has boost weight $K$ and is invariant under the two null rotations raising that weight. These operations act by
$$
       p_+\mapsto p_+,\qquad
       p_\perp\mapsto p_\perp+v p_+,\qquad
       p_-\mapsto p_-+2v\cdot p_\perp+|v|^2p_+ .
$$
For a field $A$ of boost weight $h$, invariant under the raising rotations modulo zero vectors of $\widehat\rho$, disintegrate on $m^2=p_+p_--|p_\perp|^2$. On $p_+>0$ the null rotations give translation invariance in $p_\perp$ at fixed $p_+$, and the remaining boost law fixes the density to
$$
       d\sigma_A(m^2)\,p_+^{K+2h}\,\frac{dp_+}{p_+}\,d^2p_\perp .
$$
If $K+2h>0$ there is no mass on $p_+=0$. The possible power $p_-^{-K-2h-1}$ on that ray fails local integrability at the tip and a point mass would have weight zero. If $\sigma_A\ne0$, integrating the transverse Gaussian and taking $p_+\in[1/t,2/t]$ and a compact interval of mass squared with positive measure gives
$$
                      \widehat G_{\mathcal R A,A}(te_4)
                               \ge c\, t^{-K-2h-2}                  \tag{3}
$$
for small $t$. For the bilinears (2) holds also for $\widehat G$, by the finite angular projection. Test (3) with $\eta\ge0$ nonzero. The minimum exponent for $h\ge-1$ is $4>6-14/5$. Thus the diagonal measures for the two scalar bilinears vanish. For $R$ take successively $h=1,0,-1$ with both entries at zero. The raising terms have zero measure by the preceding cases, with all cross measures then zero by positivity. This proves vanishing on $V_b$.

Finally the two-point supersymmetry Ward identities hold on $G$ by Charges, and pass to $\widehat G$ by the covariance of their differential table (Translations (5)) and the finite angular limit. One may differentiate the finite angular expansion at any positive radius. They imply that a null component has null images under both charges. Indeed its image norm squared is a sum of pairings with the original component by (4) of Charges and the Ward identity on the pair. All derivatives of null components are null by the measure formula. By the exact generation of the **multiplet** from $V_b$ in Flux (9) and Trace section 3 this kills the spinors, tops, currents and tensor. Hence $\widehat G$ is zero at positive times and everywhere by the finite harmonic expansion, a contradiction. This proves rotation covariance on the two-point functions of $V$.


## 3. The stress tensor at large distance

By section 2 its positive matrix measure is Lorentz covariant. We use the decomposition in Rotations Lemma 3. In the reflected Hilbert space with axis $a$, write $\partial$ for the corresponding multipliers $-H_a$ and $-iP_j$ in its coordinates. Then
$$
 \begin{split}
    [\Theta_{\mu\nu}(ta)]_a
          &=v^>_{\mu\nu}(t)+\partial_\mu\partial_\nu\,\pi(t),\\
       t^3\|v^>_{\mu\nu}(t)\|&\longrightarrow0,\qquad
                  \|\partial^\gamma\pi(t)\|\le C_\gamma t^{-1-|\gamma|}.
 \end{split}                                                         \tag{4}
$$
Both pieces are orthogonal to $\ker H_a$ and evolve by the heat semigroup. Here is why the spectral inputs hold.

* The zero-momentum part vanishes by the mixed current formula of Flux (9). All charges kill $\ker H_a$ by Charges, the scalar vanishes by the choice of vacuum energy, and the improvements are derivatives.
* At mass $m>0$ conservation removes all temporal components in the rest frame. The rotation-invariant positive spectral form there is given by two nonnegative measures $d\sigma_2,d\sigma_0$ on $m^2$, for the spatial traceless and trace parts, times $d^3p/E$ transported by boosts. Testing the $33$ component in a frame with spatial momentum $\mathbf p$ multiplies $(2d\sigma_2+d\sigma_0)/3$ by $(1+p_3^2/m^2)^2$. Finiteness on a fixed momentum shell with $|p_3|$ bounded below gives integrability of $m^{-4}(d\sigma_2+d\sigma_0)$ near zero. All components cost at most $C E^4/m^4$ times the sum of the measures. The norm squared is bounded by
$$
           C t^{-6}\int_{m>0}e^{-tm}m^{-4}
                                            (d\sigma_2+d\sigma_0).
$$
Thermal integrability at large mass follows from the finite spectral integrals at every positive time, testing the same diagonal component on a fixed momentum ball with a smaller heat time. Dominated convergence gives the strict little-oh of (4).
* On the open light cone the null rotations fixing a point act both unitarily on the quotient by the matrix kernel and unipotently by tensor transport. They act trivially there. The invariant symmetric tensors are the metric and $k_\mu k_\nu$, with $k$ the derivative multiplier at the null momentum. Conservation removes the metric. Thus the vector equals $k_\mu k_\nu$ times a scalar with constant spectral norm in the measure $d^3p/|\mathbf p|$. Equivalently apply $H_a^{-2}$ to the lightlike part of the time-time entry, on the open cone alone. The bound on $\pi(t)$ follows from $\int e^{-2t|\mathbf p|}d^3p/|\mathbf p|=\pi/t^2$, and derivatives insert momentum powers. There is no assumption of a gap.

For every fixed even separated word $W$ one has
$$
         \|(1-\mathsf E_0)[T_{ta}W]_a\|\le C_W/t
                                 \qquad(t\text{ large}),             \tag{5}
$$
where $\mathsf E_0$ projects onto $\ker H_a$. We check the transfer of Rotations Proposition 2 to words of any of the given weights. Decompose $W$ under the commuting even sign changes on even words. In one character, $\mathcal R_\mu W=\chi_\mu\mathcal R_4 W$ with $\chi_\mu=\pm1,\ \chi_4=1$. Put $g(x)=\omega_\infty((\mathcal R_4W)T_x W)$. For words supported in $|x|<c$ the spectral construction in section 2 gives bounded analytic functions on the closed subregions $\delta_a(x)\ge 2c+1$ and analytic continuation to $\delta_a(x)>2c$. The word on each side can be shifted by just over $c$ into its half, and its norm is then finite by Sign. No rotation of the high fields is used. On a real coordinate circle of radius $r$ this gives Fourier coefficients bounded by $C(c'/r)^{|n|}$ for fixed sufficiently large $c'$, by shifting through $\log(r/c')$.

At the axes $\chi_\mu g(\pm r e_\mu)$ is the squared norm at shift $r/2$ in the appropriate oriented space, hence nonnegative and decreasing. The common limit of the unsigned $g$ values is $l$ by the Fourier bound. Put $m_\mu=(g(r e_\mu)+g(-r e_\mu))/2$. The odd modes drop out, giving $m_\mu-m_\nu=O(r^{-2})$. If any $\chi_\mu=-1$ the opposite signs force $l=0$ and $|m_\nu|=O(r^{-2})$ for all $\nu$. Otherwise the Laplacian of $g$ is nonnegative on the axes by $E^2-\mathbf p^2\ge0$. The averaged second angular derivative on the $(\mu,\nu)$ circle at the $\mu$-axis is $-2(m_\mu-m_\nu)+O(r^{-4})$ from the second harmonic. Summing the Laplacian in polar coordinates cancels these leading differences, so
$$
     S=\sum_\mu m_\mu,\qquad (r^3 S')'\ge-C r^{-3}.
$$
Thus $r^3 S'\ge-C'$, and $0\le S-4l\le C''r^{-2}$. The individual squared norms minus their limits are nonnegative, so obey the same upper bound. Their limits are the squared norms of the invariant projections by spectral calculus. This proves (5) in both cases and then for the finite sum.

## 4. The outer surface

Let $W$ have its points in a fixed compact ball. Its expectation with the tensor is zero for odd $W$. Otherwise set
$$
           F_{\mu\nu}(x)=\omega_\infty(\Theta_{\mu\nu}(x)W).
$$
In the cone $x\cdot a>|x|/4$ use the reflection form with plane at $x\cdot a/2$. By (4)–(5) the resulting scalar product on $r\le|x|\le2r$ gives
$$
           F_{\mu\nu}=o(r^{-4})+\partial_\mu\partial_\nu P^a,\qquad
                      |\partial^\gamma P^a|\le C_\gamma r^{-2-|\gamma|}.
                                                                    \tag{6}
$$
Indeed $P^a$ is the pairing with $\pi$ in (4), and one can take a fixed separating plane locally when differentiating, since shifting the plane transfers only heat factors. The little-oh is uniform in the shell. On overlaps the potentials have Hessian difference $o(r^{-4})$. Integrating from infinity along the ray through $x$ gives a gradient difference $o(r^{-3})$ and a potential difference $o(r^{-2})$, with the supremum of the error coefficient for all radii at least $r$ in these bounds.

Take a smooth radial cutoff $f$ equal to one inside radius $r$ and zero outside $2r$, with derivative of order $j$ bounded by $C_j r^{-j}$. For the Hessian term of a rotation flux in the plane $(\rho,\sigma)$ use
$$
 \begin{split}
    \partial_\mu f\,(x_\rho\partial_\mu\partial_\sigma P
                         -x_\sigma\partial_\mu\partial_\rho P)
                       &=\partial_\mu V_\mu[P],\\
        V_\mu[P]&=\delta_{\mu\sigma}
                (x_\rho\partial_\nu f\,\partial_\nu P-\partial_\rho f\,P)
                 -\delta_{\mu\rho}
                (x_\sigma\partial_\nu f\,\partial_\nu P-\partial_\sigma f\,P).
 \end{split}                                                         \tag{7}
$$
This follows by differentiating and using $(x_\rho\partial_\sigma-x_\sigma\partial_\rho) f=0$. Choose a smooth homogeneous partition of one $\zeta_a$ subordinate to the eight cones. The integral of the first term of (6) with the flux factors is $o(1)$. For (7) integrate by parts on each piece. Where $\partial\zeta_a$ occurs, subtract a common $V[P^{b(x)}]$ using $\sum\partial\zeta_a=0$, with $b(x)$ the index of the largest $x\cdot b$. The point belongs to that cone, so each remaining difference is $o(r^{-3})$. Since $|\partial\zeta_a|\le C/r$, this contribution also tends to zero. This is the cancellation that removes the possible massless term at precisely the borderline power.

The outer flux is independent of large $r$ by conservation and equals $\omega_\infty(\mathsf M_A W)$ by the graded product rule (the tensor is even). It is therefore zero. By Translations section 6 this is the derivative along the simultaneous action on labels and positions. The finite representations integrate on every list and their derivative indices transform as vectors. Applying the identity to the rotated words along each one-parameter subgroup proves (1). For a singleton in a centered representative (1) shows in addition that $\Pi$ preserves the centered subspace. Spatial rotations preserve the time reflection form and so act unitarily, strongly continuously by smoothness on the point domain.

[Finite checks](check_simple_rotations.py) verify the small-spin exclusion, extremal coefficient weights, the null invariant tensor count and the Hessian cancellation. No test of a particular cutoff identifies an interacting vacuum as rotation invariant.
