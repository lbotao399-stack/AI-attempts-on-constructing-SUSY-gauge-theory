# The fifteen distinct electric contacts and the two leaves of one temporal clover slab

Use the [combined-spin theorem](combined_electric_spin.md) on the original thermal Wilson–Majorana lattice. The bounds and limits below hold for arbitrary sequences $|m|\le1/2592$ at $\beta=4\log N$ and $3\mid N$, including $m=-1/2592$. Each coefficient is a scalar replacement at a separated root of the spatially summed currents in [the signed history calculation](physical_current_root_contact.md).

The [middle-slice calculation](four_leaf_electric_clover.md) combines the same-slab result below with the cross terms on the two adjacent time steps.

## From generators to the physical plaquettes

Let $J_e$ denote the Hermitian outward color generators of an incident bond at a common vertex and let $c_e$ be its signed unit vector on canonically oriented temporal faces. For distinct bonds the generators commute. Subtracting the two single-bond Casimirs from their combined Casimir, and dividing by two, gives the limiting coefficient of the spatially averaged generator product:
$$
 \overline{J_e\mathbin{\cdot}J_f/\beta}
   \longrightarrow \tfrac34 c_e^T(I-\Pi)c_f=-\tfrac34 c_e^T\Pi c_f
 \qquad(e\ne f).
$$
The dot contracts the three colors in the invariant Euclidean metric. All three Casimirs in the subtraction commute, also after summing their translates with this fixed pair type.

In the common-root plaquettes $q_e+w_e$ of the preceding proof take the same upper-endpoint rotation by $\exp(sn/2)$ with a coordinate unit imaginary quaternion $n$. The first Wilson derivative is $-(\beta/2)(n\cdot w_e)k_\beta$. Differentiate on two **distinct** links in the product kernel, then contract the generators. The other factors stay unmodified. With the anti-Hermitian derivatives equal to $\pm iJ_e$ in the same outward convention, the exact relative kinetic insertion is
$$
  \beta[w_e\mathbin{\cdot}w_f]_{\rm rel}=-4J_e\mathbin{\cdot}J_f/\beta
         \quad(e\ne f).                                               \tag{1}
$$
There is no differentiated quaternion on the same link in (1). Its scalar coefficient is $3c_e^T\Pi c_f$. For $e=f$ the additional undifferentiated plaquette factor gives instead the [joined formula](physical_current_root_contact.md) and the limiting coefficient $3/2$. These statements use a color-neutral spectator at the root. A separately propagated pair of bare currents gives the absolute replacement of its $\beta^2$-scaled marked reading by this coefficient times its $\beta$-scaled unmarked reading. For a mark in either native determinant history the same coefficient replaces $3/2$ in equation (6) there, with the fixed spatial root averaged as specified. Continuous clock estimates use the same guards. A separately inserted color-carrying pin or touching the marked current requires its own contraction.

## The two values and their signs

Use normalized momentum measure on $[-\pi,\pi]^4$, set $y_\mu=1-\cos k_\mu$ and $W=\sum_{\mu\;\mathrm{axes}}y_\mu$. For distinct axes put
$$
 b=\int\frac{y_1y_2}{W}\,\frac{d^4k}{(2\pi)^4}.
$$
Values on the zero-momentum point may be set to zero. The Fourier symbol of the exact-curl projection on planes $0i,0j$ is
$$
 \Pi_{0i,0j}(k)
  =\frac{2\delta_{ij}y_0+(e^{ik_i}-1)(e^{-ik_j}-1)}{2W}.
$$
The diagonal entries integrate to $1/2$. For perpendicular positive outgoing bonds parity kills the $\sin k_i\sin k_j$ integral and the real entry is $b/2$. Reflections about the root give the same value for each outward sign choice. For the two opposite incidences on axis $i$ the incoming incidence introduces a minus sign and a displacement of one lattice site, giving $-\int \cos k_i(y_i+y_0)/W$. Setting $a=\int y_i^2/W$ temporarily with the same probability measure, permutation symmetry gives $a+3b=\int y_i=1$, hence this entry equals $1/2-2b$. Moreover $b\ge1/8$ since $W\le8$ and $\int y_1y_2=1$. The opposite coefficient per color satisfies
$$
 \tfrac12-2b=(a-b)/2
     =\frac14\int\frac{(y_i-y_j)^2}{W}\,\frac{d^4k}{(2\pi)^4}
     \ge\tfrac1{32},
$$
using $\int(y_i-y_j)^2=1$. Thus all distinct **outward** plaquette products have positive limiting scalar coefficients. Their generator products have negative coefficients.

| Distinct incidence pair | Multiplicity | Coefficient of $\beta w_e\cdot w_f$ | Coefficient of $J_e\cdot J_f/\beta$ |
|---|---:|---:|---:|
| Perpendicular | 12 | $3b/2$ | $-3b/8$ |
| Opposite on one axis | 3 | $3/2-6b$ | $-3/8+3b/2$ |

Their sums are $9/2$ and $-9/8$ respectively. For the actual common $(0,i)$ orientation of the two leaves of a clover on the same time slab, the positive bond contributes the loop $V_iU_i^{-1}$ and the negative bond contributes $U_{-i}^{-1}V_{-i}$, the **inverse** of its outward loop. Here $U,V$ are the lower and upper spatial links in temporal gauge. Inversion negates its imaginary part without changing the other leaf. Thus the coefficient for $\beta$ times the squared Euclidean norm of the sum of the two equally oriented quaternion vectors is
$$
  \tfrac32+\tfrac32-2(\tfrac32-6b)=12b .                            \tag{2}
$$
On two perpendicular planes, all four cross terms between their two-leaf sums cancel in this color trace, by their two orientation differences and the common $3b/2$ coefficient. Any original scalar clover prefactor multiplies a squared reading by its square. The cross terms involving leaves on opposite time slabs in the full four-leaf clover are still needed for its complete contact. Equation (2) evaluates the two specified loops at an empty separated step.

## An exact enclosure on the infinite lattice

Let $x_i=\cos k_i$, $P=(x_0+x_1+x_2+x_3)/4$. Translation of all four momenta by $\pi$ preserves $(x_i-x_j)^2$ and reverses $P$. The opposite entry per color is therefore
$$
 \tfrac12-2b=\frac1{16}\int\frac{(x_i-x_j)^2}{1-P^2}\,
                              \frac{d^4k}{(2\pi)^4}.
$$
Expand in the nonnegative terms $P^{2n}$. For any integer $L\ge1$ the truncation after $n=L-1$ is a lower bound. Since $|x_i-x_j|\le4(1-|P|)$, the omitted part is at most $\int(P^{2L}-P^{2L+2})\,d^4k/(2\pi)^4$. Each moment is rational: the constant Laurent coefficient of $(2\cos k)^j$ is $\binom{j}{j/2}$ for even $j$ and zero for odd $j$. Binomial convolution gives the moments of the sum of independent variables and the two extra coordinate factors. With $L=96$ [the exact replay](check_distinct_electric_contacts.py) gives the following simultaneous outward enclosures:
$$
 \begin{aligned}
  206624/10^6 &\le 3/2-6b \le 206626/10^6,\\
  323343/10^6 &\le 3b/2   \le 323344/10^6,\\
 2586748/10^6 &\le 12b     \le 2586752/10^6 .
 \end{aligned}
$$
An independent finite Fourier evaluation in the script verifies every entry of the six-by-six outward projection at sides two and four, including the periodic zero mode. The pressure and combined-spin proof justify using the infinite-lattice constants on the interacting refinement. Their positive values concern these separated color contractions. The sign of the full unmarked Ward numerator remains open.
