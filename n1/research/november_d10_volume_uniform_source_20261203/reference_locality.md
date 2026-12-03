# Two local resolvent approximations give a reference-volume rate

At physical spacing $a$ in fixed units, choose the same parameters on every rectangular torus. Assume $0<\mu a\le m=m_a\le 1/2592$ with fixed $\mu>0$, and $\beta(a)=a^{-16}$ for all sufficiently small $a$. The family includes $m_a=\mu a$. Integrate the original compact SU(2) Wilson gauge field and one adjoint Wilson–Majorana field, with spatially periodic and temporally antiperiodic fermions. The positive bare mass and the fast-growing stiffness are restrictions on this supplier. The usual logarithmic stiffness family and a massless Ward calibration require further estimates.

Let $\sigma_{a,P}=V^{-1}\partial_m\log Z$ and let $c_{a,P}$ be the diagonal coefficient of the equal-slice hole excess in (4) of [the scalar excess calculation](scalar_excess.md). Write $P=\min_\nu(aN_\nu)$ for the shortest physical period. There are volume-independent reference values $\sigma_{\rm flat}(m),c_{\rm flat}(m)$ specified below. For either pair $A_{a,P},A_{\rm flat}(m)$ and **each fixed** $P>0$,

$$
 \limsup_{a\downarrow0} a^{-3}|A_{a,P}-A_{\rm flat}(m_a)|
 \le C\big(P^{-3}+\mu^{-1}P^{-4}\big).                         \tag{1}
$$

The bound also holds with a supremum over all admitted boxes of shortest physical period at least $P$ inside the limsup. In particular any two such volumes have coefficient difference bounded by twice the right side at the $a^{-3}$ scale. At the $a^{-2}$ scale required by the hole excess, their difference tends to zero. Equation (1) controls a compact-source subtraction at its actual precision and permits the outer $P\to\infty$ limit after the cutoff limsup. It gives no assertion of a fixed-volume limit for the rescaled scalar difference. The flat values are reference constants for the two specified coefficients only.

### The two reference constants

Put $x=1+m$, $B=x+W_s=(4+m)I-\frac12\sum_{i=1}^3(T_i+T_i^*)$, separately on each time slice. Its spatial/colour part acts on all four original spin components as the identity on spin. For $m>0$, let $\mathbb E$ denote the probability with density $Z^{-1}e^{-\beta S_g}\operatorname{Pf}(C D)/\operatorname{Pf}(C)$, $D=D_W(m;U)$, in the prescribed orientation. For $O=I$ or $O=B^{-1}$ set

$$
 T_U(O)=\tfrac12\operatorname{Re}\operatorname{tr}_{12}
                  [D^{-1}O]_{00}.
$$

Then $\sigma_{a,P}=\mathbb E T_U(I)$ and

$$
 c_{a,P}= x\,\mathbb E T_U(I)-x^2\,\mathbb E T_U(B^{-1}).          \tag{2}
$$

For the second identity, vary the scalar mass kernel on every slice by $tB^{-1}(U)$, held fixed while differentiating at $t=0$. It is real symmetric on spatial/adjoint-colour indices and gauge covariant, and the canonical action perturbation is $\lambda^T C B^{-1}\lambda/2$ with both spatial endpoints on the same slice. The exact finite Berezin derivative of the partition gives $\mathbb E\,\operatorname{Re}\operatorname{Tr}(D^{-1}B^{-1})/2$. The coherent derivative is the hole insertion $\mathrm d\Gamma((B^{-2})^{\mathsf T})$, since $B^{-1/2} B^{-1} B^{-1/2}=B^{-2}$. In (3)–(4) of the scalar excess calculation, summing both endpoint projectors also gives $x^2\mathrm d\Gamma((B^{-2})^{\mathsf T})$. Divide by the number of spacetime sites and apply translation invariance to obtain (2). The positive sign in $T_U$ is the derivative of the partition, which is the negative of the scalar action insertion. This step uses the same physical normalization on both representations. Define $T_{\rm flat}(O)$ by the identical diagonal formula on the infinite lattice with identity links. The two constants in (1) are $T_{\rm flat}(I)$ and $xT_{\rm flat}(I)-x^2T_{\rm flat}(B_{\rm flat}^{-1})$. [Scalar-kernel coherent dictionary, Eqs. (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md) · [Original sign and inverse, Eqs. (5)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/currents/positive_mass_contact.md)

### Plaquette control in a finite chart

Fix an integer $k\ge2$ with $8k+4<\min_\nu N_\nu$. For $\beta\ge2$, the expectation of $u_p=1-\operatorname{tr}_{\bf2}U_p/2$ on **each** plaquette is bounded by

$$
 A_\beta=\frac2\beta\,[48+4\log(6\pi)+6\log9+6\log\beta].         \tag{3}
$$

Indeed $\log Z$ is convex in $\beta$ for the positive original density, and $-\partial_\beta\log Z=\mathbb E S_g$. At $\beta/2$ one has $Z\le9^{6V}$ by $\|D\|\le m+8$. At $\beta$ the [vacuum compression](signed_pressure.md) gives $Z\ge Z_g$. To bound $Z_g$ from below, restrict the $4V$ links only in this comparison to fundamental angles $\theta\le\beta^{-1/2}$. Each cap has Haar mass at least $\beta^{-3/2}/(6\pi)$ by the SU(2) density $(2/\pi)\sin^2\theta$ and $\sin\theta\ge\theta/2$ there. The geodesic triangle inequality bounds each plaquette angle by $4\beta^{-1/2}$, hence $S_g\le48V/\beta$ on these configurations. Taking the secant between $\beta/2$ and $\beta$ gives $\mathbb E S_g/V\le A_\beta$. Each orientation contributes a nonnegative term and $u_p$ is translation invariant in mean on the original thermal torus. No plaquette is constrained in the measure whose coefficient is being estimated.

In the injective coordinate box $[-3k,3k]^4$ choose the frame transported from its center by moving along the coordinate axes in a fixed order. Trivialize the spin seam on this chart. For each link in $[-2k-1,2k+1]^4$ the two paths to its endpoints, closed by that link, reduce to one another by commuting adjacent perpendicular steps, then cancelling adjacent inverse steps. Both paths are coordinate ordered apart from a single appended step; even the coarse count $C k^2$ adjacent exchanges suffices. All intervening squares stay in the larger box. The gauged link is a product of at most $Ck^2$ conjugates of such plaquettes or their inverses. Denote the largest resulting adjoint link distance from the identity on the smaller box by $\delta$. Since $\|I-\mathrm{Ad}(U_p)\|^2=4\sin^2\theta_p\le8u_p$, unitary telescoping, the bound on the square of the maximum by the sum of the squares, and (3) give

$$
 \mathbb E\delta^2\le C k^8 A_\beta,\qquad
 \mathbb E\delta\le C k^4\sqrt{A_\beta}.                         \tag{4}
$$

No global gauge choice or near-trivial thermal holonomy is required. The original integrations include all topologies. A separately conditioned topological sector would need its own concentration bound.

### The local row and column approximation

Write $D_0$ for the identity-link infinite-lattice Wilson matrix at the **same** positive mass. Its column Green function and that of $D_0^{-*}$ obey the mass-uniform bound

$$
 \|G_0(z)\|+\|G_0^*(z)\|\le C(1+|z|_\infty)^{-3}.                \tag{5}
$$

To prove (5), the free symbol is $m+\sum_\nu(1-\cos p_\nu)+i\sum_\nu\gamma_\nu\sin p_\nu$. Near the origin its smallest singular value is at least a constant times $m+|p|$, and it is bounded below away from a fixed neighborhood independently of $m$ in the cap. Differentiating the inverse gives order-$l$ derivatives bounded by $C_l|p|^{-1-l}$ for $0<|p|\le1$; away from the origin they are uniformly bounded. Split the momentum neighbourhood into smooth dyadic annuli of radius $\rho$. Integration by parts up to five times in a coordinate of maximal $|z_\nu|$ gives each annular Fourier coefficient the bound $C\rho^3(1+\rho|z|_\infty)^{-5}$. The geometrical sum is bounded by $C(1+|z|_\infty)^{-3}$. The smooth complementary part has at least fifth-power decay. This proves (5) on the infinite lattice, including uniformly as the positive mass tends to zero.

Take a unit spin-colour basis vector $e$ at the center. Let $b_U=e$ or $B^{-1}e$, and let $b_0$ be its infinite flat counterpart. For the latter choice the source is confined to one time and $\|b_0(y)\|\le x^{-1}(3/(4+m))^{|\mathbf y|_1}$ by the spatial Neumann series. Thus $g=D_0^{-1}b_0$ and $h=D_0^{-*}e$ obey (5). For $g$ this follows by convolving (5) with the exponential spatial kernel, splitting at $|\mathbf y|_\infty=|z|_\infty/2$. In particular their $\ell^2$ norms are bounded independently of $m$.

Choose a cutoff $\chi$, equal to one on $[-k,k]^4$, zero outside $[-2k,2k]^4$, with neighbouring values differing by at most $1/k$. Embed $\chi g$ and $\chi h$ in the finite torus in the local frame. For $b_U=B^{-1}e$ one has

$$
 \|b_U-\chi b_0\|\le C(\delta+e^{-\kappa k})                        \tag{6}
$$

with a fixed $\kappa>0$. Indeed $\|B^{-1}\|\le1/x\le1$ and $e-B\chi b_0$ is the sum of the spatial-cutoff commutator on an exponentially small tail and a link perturbation bounded by $C\delta\|\chi b_0\|$. For $b_U=e$ the difference in (6) is exactly zero. Put

$$
 r=b_U-D\chi g,\qquad s=e-D^*\chi h .
$$

The link perturbations have operator norm at most $C\delta$ on columns supported in the smaller box. The cutoff commutator has coefficients of size at most $C/k$ on the annulus between radii $k-1$ and $2k+1$. By (5) its output there has pointwise size $C k^{-4}$ at each of at most $Ck^4$ sites. Combining with (6) gives $\|r\|+\|s\|\le C(k^{-2}+\delta)$. Pairing the commutator directly against $\chi h$ gains the factor $C k^{-3}$ at each site of that annulus. The exponential error in (6) is also $O(k^{-3})$, so $|\langle\chi h,r\rangle|\le C(k^{-3}+\delta)$. The exact simultaneous row/column residual identity is

$$
 \langle e,D^{-1}b_U\rangle-\langle e,D_0^{-1}b_0\rangle
   =\langle\chi h,r\rangle+\langle s,D^{-1}r\rangle .              \tag{7}
$$

Indeed the first term on the left differs from $\langle e,\chi g\rangle$ by $\langle e,D^{-1}r\rangle$, and $e=D^*\chi h+s$. Bounding the last term by $\|D^{-1}\|\le1/m$, taking (4), and summing the twelve diagonal entries proves the finite-size estimate for **both** coefficients in (2):

$$
 |A_{a,P}-A_{\rm flat}(m)|
 \le C\left[k^{-3}+k^4\sqrt{A_\beta}
          +m^{-1}\left(k^{-4}+k^8 A_\beta\right)\right].           \tag{8}
$$

The constant is numerical for this Wilson stencil and the stated mass cap. The estimates contain no scale-dependent quantity in $C$. In particular no full-box inverse or topology comparison is hidden in the local approximation; only the last term uses the global accretive resolvent norm.

### Cutoff first

For all tori of shortest physical period at least a fixed $P$, take $k=\lfloor P/(16a)\rfloor$. For small $a$ this satisfies the chart condition and $k\ge P/(32a)$. With $\beta=a^{-16}$, (3) is $O(a^{16}(1+|\log a|))$. After dividing (8) by $a^3$, the two gauge terms are respectively $O(P^4 a\sqrt{1+|\log a|})$ and $O(\mu^{-1}P^8a^4(1+|\log a|))$, vanishing for fixed $P$. The two remaining terms give (1). The same argument works for $\beta=a^{-K}$ with $K>14$; $K=16$ gives the displayed explicit powers.

For a scalar test supported in a fixed compact chart, replacing its actual linear identity coefficient by the flat one costs the difference in (1) times the bounded quadrature $a^4\sum j$. For the two-source diagonal hole term the cost is $a^{-2}|c_{a,P}-c_{\rm flat}(m)|$ times bounded diagonal quadrature and $x^{-2}$. This cost vanishes in each inner limit with the same fixed reference at all volumes. The cyclic connected Hessian and the other renormalized source degrees require additional estimates. PR #268 controls scalar slopes at much slower stiffness growth, including negative masses; its finite-size and stiffness errors have a different precision from (8). [PR #268 signed pressure comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_thermal_pressure_limit.md)

### A unique limit for the remaining hole excess on this family

At a fixed spatial displacement $v\in\mathbb Z^3$, perturb each slice matrix in the previously admitted scalar-kernel direction

$$
 S_v=\tfrac12\sum_y(\Pi_y B^{-1}\Pi_{y+v}+\Pi_{y+v}B^{-1}\Pi_y).
$$

The perturbation is real symmetric, spin-independent, gauge covariant and held fixed when differentiating. The first-derivative dictionary used in (2), and translation invariance, now give $K(0,v)=x^2\,\mathbb E T_U(S_v)$ for the actual kernel in [scalar excess, Eq. (3)](scalar_excess.md). Indeed the mean of $\mathrm d\Gamma((B^{-1/2}S_v B^{-1/2})^{\mathsf T})$ sums exactly the paired ordered terms defining the translated $K(y,y+v)/x^2$. At the center, $S_v e=(\Pi_{-v}+\Pi_v)B^{-1} e/2$ and the same holds for its flat counterpart. For each fixed $v$ in the local chart, (6) remains true after these projections. The free Green column applied to this two-site source obeys (5) with a constant depending on $v$. Consequently (8) gives $K(0,v)-K_{\rm flat}(m_a;v)\to0$ uniformly on all tori of shortest physical period at least a fixed $P$. Here $K_{\rm flat}(m;v)=x^2 T_{\rm flat}(S_v)$.

Extend the centered finite-torus displacement kernel by zero outside its chosen representatives. Its uniform bound $6(3/4)^{|v|_1}$ is [scalar excess, Eq. (5)](scalar_excess.md). The free kernel also has an exponentially summable second moment uniformly as $m\downarrow0$, since $S_{v,\rm flat}e$ has norm bounded by $C(3/4)^{|v|_1}$ and (5) bounds the two Green entries. Dominated summation therefore identifies the full matrix on the original law:

$$
 b_{ij}(a,P)-b_{ij,\rm flat}(m_a)\longrightarrow0,\qquad
 b_{ij,\rm flat}(m)=\frac1{2x^2}\sum_{v\in\mathbb Z^3}v_i v_j K_{\rm flat}(m;v).
$$

The convergence is uniform over the same physical periods. For $m_a\to m_*\in[0,1/2592]$, each flat Green entry tends to its value at $m_*$ by the integrable majorant $C(1+|p|^{-1})$ on the Brillouin zone. Spatial inverse entries converge by their uniformly convergent Neumann expansion. Thus $b_{ij,\rm flat}(m_a)\to b_{ij,\rm flat}(m_*)$. Combining these conclusions and (1) with [the actual equal-slice expansion, Eqs. (6)–(8)](scalar_excess.md), for every smooth compact joint test $F$ one gets

$$
 \mathcal E_{a,P}(F)
 -\frac{a^2c_{\rm flat}(m_a)}{x^2}\sum_{t,y}F(at,ay;at,ay)
 \ \longrightarrow\
 \sum_{i,j=1}^3 b_{ij,\rm flat}(m_*)\int
          \partial_{y_1^i}\partial_{y_2^j}F(t,y;t,y)\,dt\,d^3y .
$$

This limit uses a common prescribed subtraction at every volume and all compact tests on the chart. Its value is independent of the physical period once the support embeds, hence survives the outer limit. The unmodified logarithmic-mass Hessian also contains a separate cyclic covariance.

### Validation

[ReferenceParametrix.lean](ReferenceParametrix.lean) proves (7) for linear equivalences and two dual rows, and the norm estimate with independent bounds on the direct pairing, left residual, inverse and right residual. The strict run with official Lean 4.36.0 in the previously pinned Mathlib environment used `lake env lean -DwarningAsError=true --stdin < /workspace/d10-301/n1/research/november_d10_volume_uniform_source_20261203/ReferenceParametrix.lean`. Both `two_residual_identity` and `two_residual_bound` reported only `propext, Classical.choice, Quot.sound`. The physical identification, concentration, Green estimates and limits are analytic.

The following exact rational check uses the $2^3\times2$ free AP theta-zero background as a finite identity test. Its eight spatial momenta have vanishing spatial sines, so the coherent pair shear is the identity. For each of the six spin-colour modes at each spatial momentum the middle factor is $B$ on the hole and one on the occupied state. Its two-slice hole probability is $B^2/(1+B^2)$. Independently the original Wilson symbol at its two AP temporal momenta gives the Pfaffian factor $(B^2+1)^6$. The check uses both formulas, all eight displacements, and the full scalar direction $B^{-1}$ to verify the displacement and homogeneous responses. The asymmetric two-sided residual check is over an exact rational two-dimensional space.

~~~python
from fractions import Fraction as Q
from itertools import product

p = list(product((0, 1), repeat=3))
sgn = lambda u, v: (-1)**sum(i*j for i, j in zip(u, v))
checks = 0
for m in (Q(1,2592), Q(1,8192), Q(1,7)):
    x = 1+m
    B = [4+m-sum((-1)**i for i in u) for u in p]
    directions = []
    for v in p:
        entry = sum(sgn(u,v)/b for u,b in zip(p,B))/len(p)
        direction = [entry*sgn(u,v) for u in p]
        directions.append(direction)
        # The AP matrix at a given spatial momentum has real part B,
        # and its imaginary temporal spin part has square -1.
        trace_reading = sum(6*d*b/(1+b*b) for d,b in zip(direction,B))/len(p)
        hole_reading = sum(6*(b*b/(1+b*b))*(d/b)
                           for d,b in zip(direction,B))/len(p)
        assert trace_reading == hole_reading
        checks += 1
    assert list(map(sum,zip(*directions))) == [1/b for b in B]
    sigma = sum(6*b/(1+b*b) for b in B)/len(p)
    kernel_sum = sum(6/(1+b*b) for b in B)/len(p)
    excess = sum(6*(b*b/(1+b*b))*(x/b-x*x/(b*b)) for b in B)/len(p)
    assert excess == x*sigma-x*x*kernel_sum

from operator import sub
vecsub = lambda a,b: tuple(map(sub,a,b))
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
act = lambda A,u: tuple(dot(row,u) for row in A)
D = ((Q(2),Q(1)), (Q(-1),Q(3)))
inverse = ((Q(3,7),Q(-1,7)), (Q(1,7),Q(2,7)))
e, h = (Q(1),Q(0)), (Q(1,5),Q(-1,7))
for i,j in product(range(4),repeat=2):
    b, g = (Q(i),Q(j+1)), (Q(j,3),Q(i+1,9))
    r,s = vecsub(b,act(D,g)), vecsub(e,act(zip(*D),h))
    assert dot(e,act(inverse,b))-dot(e,g) == dot(h,r)+dot(s,act(inverse,r))
print(f"{checks} displaced AP traces, 3 homogeneous hole excesses, 16 residual identities passed")
~~~

Executed from this directory by extracting the single `~~~python` block and running it with isolated CPython. Output: `24 displaced AP traces, 3 homogeneous hole excesses, 16 residual identities passed`. Derivation and formalization by OpenAI Codex, local-price research lane, under human operator Renko6626.
