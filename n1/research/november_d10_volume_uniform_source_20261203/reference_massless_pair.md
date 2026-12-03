# The full quadratic scalar distribution on a massless high-stiffness Wilson history

Use the compatible cubic tori, original temporal AP spin structure and common calendar of [the scalar reference comparison](reference_massless.md). Set the *bare* mass to zero. At each fixed finite lattice, write $w(\boldsymbol m;U)$ for the undivided canonical Majorana Pfaffian as a polynomial in arbitrary independent original onsite mass shifts. Write $Z(\boldsymbol m)$ for its full Wilson gauge integral. The connected kernel for linear mass marks is

$$
 \Pi_{N,\beta}(y,z)=
   \partial_{m_y}\partial_{m_z}\log Z\big|_{\boldsymbol m=0}.
$$

This includes $y=z$. A physical scalar mass profile enters as $\delta m_y=a f(ay)$; for a smooth compact joint test $F$ in two four-dimensional variables the exact smear is $W_{a,P}(F)=a^2\sum_{y,z}\Pi_{N,\beta}(y,z)F(ay,az)$. We give one volume-independent local counterterm and prove a seminorm bound for the full subtracted functional, including the cyclic part of this susceptibility, on a possibly strengthened high-stiffness calendar. Replacing an additive mass by a logarithmic mass changes the Hessian by an explicit same-site first derivative.

## The free kernel and its image estimate

At central flat holonomies the full adjoint operator is the free one with its AP seam. Define the spin-color kernel on the unit lattice by the Fourier coefficients $S_\infty(h)$ of

$$
 S(p)=\frac{W(p)I-i\sum_\nu\gamma_\nu\sin p_\nu}
           {W(p)^2+\sum_\nu\sin^2 p_\nu}\otimes I_3,\qquad
 W(p)=\sum_\nu(1-\cos p_\nu).
$$

The value at $p=0$ is immaterial for the integral. Let $S_N(h)$ be the corresponding normalized Fourier sum at cubic torus momenta shifted by $\pi/N$ in time. Either common Fourier sign convention may be used. With $\rho=|h|_\infty$, the bounds for the full spin-color matrix norm are

$$
 \|S_\infty(h)\|\le C(1+\rho)^{-3},\qquad
 \|S_N(h)-S_\infty(h)\|\le C N^{-3}\quad(\rho\le N/2).              \tag{1}
$$

To prove them, choose a smooth partition in a fixed ball about zero into dyadic annuli of radii $R$, and a smooth periodic remainder. On each annulus the symbol derivatives of order $j$ are bounded by $C_jR^{-1-j}$, by the Wilson denominator comparison and quotient rule in [the flat estimates](reference_flat.md). For a shell with its smooth cutoff included, integration by parts six times along a maximal Fourier coordinate, or the trivial integral, bounds its $h$-coefficient by $CR^3(1+R|h|_\infty)^{-6}$. This also holds for the outer smooth piece with $R$ of order one. Summing over all $R$, split at $(1+\rho)^{-1}$ to obtain the first bound. For the second, use shells $R\ge c/N$. Their discrete coefficient differs from the infinite one by images $h+N\ell$, $\ell\ne0$, with thermal winding phases of modulus one. At a centered $h$ their total cost per shell is $CR^3(NR)^{-6}\sum_{\ell\ne0}|\ell|_\infty^{-6}$. Summing shells gives $CN^{-3}$. The integral of the remaining ball costs $CN^{-3}$; its grid sum has $O(1)$ nodes each at radius at least $\pi/N$ by AP and costs the same. The conditional convergence of a bare sum of $|h+N\ell|^{-3}$ is never used.

For the free connected scalar kernel, exact differentiation of the Majorana Pfaffian at invertible free $D$ gives, for every pair of sites,
$$
 \Pi_N(h)=-\tfrac12\operatorname{Tr}_{\rm spin,color}[S_N(h)S_N(-h)].
$$
Define $\Pi_\infty$ by the same formula with $S_\infty$. Both are even in $h$ by trace cyclicity. The $N$ kernel is periodic even though a gluino is AP. Equation (1) implies

$$
 |\Pi_\infty(h)|\le C(1+\rho)^{-6},\qquad
 |\Pi_N(h)-\Pi_\infty(h)|
 \le C N^{-3}\big[(1+\rho)^{-3}+N^{-3}\big]\quad(\rho\le N/2).       \tag{2}
$$

## A local subtraction in the joint test variables

Choose a single real smooth compact even cutoff $\chi$ on $\mathbb R^4$ equal to one on a fixed ball about the origin. For the symmetric part $F_s=(F+F^{\rm op})/2$ set
$$
 T_2 F_s(u;v)=\sum_{|\alpha|\le2}
                 \frac{v^\alpha}{\alpha!}\partial_2^\alpha F_s(u,u),
 \qquad
 C_a(F)=a^2\sum_{y,h\in\mathbb Z^4}
      \Pi_\infty(h)\,\chi(ah)\,T_2 F_s(ay;ah).                        \tag{3}
$$
This rule uses the same infinite-lattice coefficients and fixed physical radius at every period; it acts only on diagonal jets of order at most two. Include both tests' support in $K\times K$, with $K$ in a fixed box in an embedded physical chart. Take the periods large enough that differences of two points of $K$ and the support of $\chi$ fit inside the centered displacement cell, with the chosen chart away from its own cut. Translation of the origin is immaterial on the original discrete lattice when the same sampling origin is used in the regulator and its counterterm.

One obtains the bound
$$
 |a^2\sum_{y,h}\Pi_N(h)F(ay,ay+ah)-C_a(F)|
 \le C_{K,\chi,a_0,P_*}\max_{|\alpha|\le3}\|\partial^\alpha F\|_\infty ,
 \qquad 0<a\le a_0,\quad P=Na\ge P_* .                              \tag{4}
$$
Here $P_*$ also embeds the chart and its displacement cell. To see this, first replace $\Pi_N$ by $\Pi_\infty$ in the first sum only. At most $C_K a^{-4}$ sites $y$ contribute, and $\rho\le D/a$ for a constant physical displacement $D$. The error from (2) is at most
$C_K a^{-2} [N^{-3}(1+D/a)+N^{-6}(1+D/a)^4]\|F\|_\infty$,
bounded uniformly because $N=P/a$. The full finite-torus sum equals its value on $F_s$.

With $\Pi_\infty$, subtract (3) inside the sum. For $|ah|$ in a fixed ball on which $\chi=1$, Taylor's theorem gives a remainder bounded by $C(a\rho)^3\max_{|\alpha|=3}\|\partial^\alpha F_s\|_\infty$. By (2), the sum of $\rho^3(1+\rho)^{-6}$ up to radius $C/a$ is $O(1+a^{-1})$ in four dimensions. Including $a^2$, the site count and the Taylor factor gives a bounded contribution. Outside that ball, nonzero terms lie at bounded physical displacements, and the cutoff Taylor polynomial is bounded by the displayed seminorm with fixed constants. The tail of $(1+\rho)^{-6}$ above radius $c/a$ is $O(a^2)$, also sufficient after the site count. Enlarging constants for coarse $a$ proves (4). No scalar coincidence was omitted. On tests vanishing near the full diagonal the subtraction is zero.

## The original signed law on the common calendar

At fixed $N$ all amplitudes $w,\ \partial_{m_y}w,\ \partial_{m_y}\partial_{m_z}w$ are smooth gauge-invariant polynomials before integration. The fixed-period central logarithm gives, uniformly over the finite list of site labels at fixed $N$, convergence of their normalized integrals to the corresponding free AP center readings. The center vacuum is strictly positive. Subtract the product of the two normalized first derivatives to obtain the exact connected Hessian. Consequently there is a finite threshold such that
$$
 \max_{y,z}|\Pi_{N,\beta}(y,z)-\Pi_N(z-y)|\le N^{-8}                 \tag{5}
$$
for every $\beta$ above that threshold. At each $a_k$ take the largest of these finitely many thresholds and the existing scalar thresholds for $1\le j\le k$; the original action and the shared bare parameters at each cutoff are the same for every accepted observable. The error of (5) on a compact joint test is at most $C_K a^{-6}N^{-8}\|F\|_\infty$, uniformly bounded and tending to zero in the inner cutoff limit. Thus (4) holds for the complete integrated signed connected scalar kernel with (3) on this common family. The continuum/subsequential statements use the cutoff at each fixed period first and physical periods second. No exchange is needed.

One may add the product of the two scalar one-point functions after the same fixed-reference one-point subtraction proved in [the scalar comparison](reference_massless.md); translation invariance and its $O(N^{-6})$ massless reference error bound this disconnected term. A logarithmic-mass profile at $x=1$ adds the contact $a^2 b_{N,\beta}\sum_y F(ay,ay)$. Subtracting its analog with the same fixed-reference slope costs $O(a^{-2}N_*^{-6})$ on that compact chart and gives the corresponding full logarithmic-mass estimate. These claims use a specific local Taylor prescription for the quadratic scalar channel at bare mass zero. The large stiffness thresholds do not prove a physically calibrated interacting trajectory, estimates on other local composite fields, all higher scalar source orders or D10 closure.
