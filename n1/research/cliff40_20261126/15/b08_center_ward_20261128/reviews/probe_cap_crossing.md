# The loss of the period-39 Ward root at the lower mass bound

Use the probe $(1-u)\chi^E+u\chi^B$, the original two projections and the original signed compact action. For $N=36,39,42$, there is a common positive interval of bare couplings on which, throughout $0\le u\le1$ and $|m|\le1/2592$, the determinant is positive and the resulting Ward quotient satisfies
$$
 \frac9{10}<\partial_m\mathfrak m_N<\frac{11}{10},\qquad
 15<10^6\partial_u\mathfrak m_N<300 .
 \tag{1}
$$

At period $36$ no probe in this family has a zero in the mass cap. At period $42$ each probe has exactly one. At period $39$ the largest magnetic weight $u_*(g)$ for which the root lies in the cap satisfies
$$
 762548056<10^9u_*(g)<762548057 .
 \tag{2}
$$
The bare root is inside $(-1/2592,0)$ for $u<u_*(g)$, equals $-1/2592$ at $u=u_*(g)$, and leaves the admissible interval for $u>u_*(g)$. On the interior of every existing root curve, (1) gives
$$
 -\frac1{3000}<\frac{d m_{*,N}}{du}=
 -\frac{\partial_u\mathfrak m_N}{\partial_m\mathfrak m_N}
 <-\frac3{220000}.
$$

**Certificate.** The [checker](check_probe_cap_crossing.py) computes the [twelve electric and magnetic rows](split_probe_roots.md) at $t=N/3$ and at $t\pm1$ directly from the two boson and fermion images. It forms the centered difference of the summed current rows. Every original row is affine in $u$, so both numerator $P$ and determinant $\delta$ are quadratic. In the basis $((1-u)^2,2u(1-u),u^2)$ their three coefficients are the electric product, the half-sum of both mixed products, and the magnetic product of the respective signed row contractions. Denote the coefficients of $P$ by $a,b,c$ and those of $\delta$ by $A,B,C$. The coefficients in the same basis of $\delta\partial_uP-P\partial_u\delta$ are exactly
$$
 2(bA-aB),\qquad cA-aC,\qquad 2(cB-bC).
 \tag{3}
$$

For two quadratics in this basis with coefficients $f_i,h_j$, their product in the degree-four Bernstein basis has coefficient
$$
 \frac1{\binom4k}
 \sum_{\substack{0\le i,j\le2,\ i+j=k\\\mathrm{polynomial\ degrees}}}
 \binom2i\binom2j f_i h_j .
$$
All basis functions are nonnegative on $[0,1]$ and sum to one. Divide the mass cap into eight equal closed subintervals. Using 128-bit Arb arithmetic and a first-order mass jet, the checker verifies $A,B,C>0$ and compares, coefficient by coefficient,
$$
 \tfrac9{10}\delta^2
 <\delta\partial_mP-P\partial_m\delta
 <\tfrac{11}{10}\delta^2 .
$$
For each coefficient in (3) it evaluates the value at the mass-cell midpoint plus its interval derivative times the whole midpoint displacement. This encloses the coefficient on that cell by the mean-value theorem. Multiplying (3) by the constant polynomial with degree-two coefficients $(1,1,1)$ elevates it to degree four. The checker verifies the second pair of strict inequalities in (1) against $\delta^2$ coefficient by coefficient.

At $m=0$ the electric numerator is positive at every tested period, so (1) makes the quotient positive there for all $u$. At $m=-1/2592$ the electric numerator is positive at $36$, while the magnetic numerator is negative at $42$. At $39$ the lower endpoint numerator has opposite strict signs at the two rational probe weights in (2). Monotonicity in $u$ locates its sole zero. Monotonicity in $m$ gives the stated counts. Run `python3 -B check_probe_cap_crossing.py` beside `check_finite_ward_endpoints.py` with python-flint 0.9.0.

The ball calculation proves the inequalities for the compact reference rows. Each electric and magnetic row divided by $g^2$ then converges with its mass derivative by [the fixed-period signed compact residue, §1](../../b08_physical/determinant/sources/compact_ward_root.md). Affine probe dependence gives the corresponding uniform convergence of the rows and their $u$ derivatives on the rectangle. The reference determinant has a positive minimum there. Division and the strict certified margins give (1), (2), and the root counts at sufficiently small positive $g$. The numerical value of a coupling threshold for the prescribed running law remains undetermined.
