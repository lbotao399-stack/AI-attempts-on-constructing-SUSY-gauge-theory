# The first fixed period with a compact Wilson Ward root for N ≥ 9

Use the original four-component full probe, the thermal separation $t=N/3$, and the canonical Wilson mass interval $I=[-1/2592,1/2592]$. Let $\mathfrak m_{N,0}$ be the fixed-period $g\downarrow0$ limit of the original Ward quotient. For each $N=9,12,\ldots,42$,

$$
 \frac{49}{50}<\partial_m\mathfrak m_{N,0}(m)<\frac{53}{50}
 \qquad(m\in I).
 \tag{1}
$$

For $N=9,12,\ldots,36$, the minimum of $10^6\mathfrak m_{N,0}$ on $I$ exceeds $119$. The signed lower endpoints and unique roots on $I$ have the following rational enclosures. The variable $m_{*,N}$ is the bare mass at the zero.

| $N$ | $10^6\mathfrak m_{N,0}(-1/2592)$ | $10^9m_{*,N}$ |
|---|---|---|
| 36 | $(119,120)$ | no zero |
| 39 | $(-26,-25)$ | $(-360841,-360840)$ |
| 42 | $(-122,-121)$ | $(-265249,-265248)$ |

The complete signed Haar integral has the same root count, the same open brackets, and the derivative bounds (1) at all sufficiently small positive $g$, simultaneously for these twelve periods.

**Calculation.** Use the six full rows (10), their centered time derivatives (14)–(15), and the harmonic term (12)–(13) of the [finite-period reference determinant](../../b08_physical/determinant/all_period_reference_determinant.md). Compute $\sinh\omega_b=\sqrt{w(2+w)}$ and

$$
 \cosh\omega_f-1=\frac{(w+m)^2+S^2}{2b},\qquad
 \sinh\omega_f=\sqrt{(\cosh\omega_f-1)(\cosh\omega_f+1)},\qquad
 b-\cosh\omega_f=
 \frac{w^2+\sum_{i\,{\rm spatial\ axes}}(1-\cos k_i)^2+2m(1+w)+m^2}{2b}.
$$

For both energies the forward image at $t$ is $(\cosh\omega+\sinh\omega)^{-t}$, and the backward image is its square because $N=3t$. For the spatial zero mode (13) gives, directly at the central time,

$$
 \partial_0^c U=-\tfrac12(b-b^{-1})\,\mathrm{scalar},\qquad
 \partial_0^c\mathrm{scalar}=-\tfrac12(b-b^{-1})U,\qquad b=1+m .
$$

Each spatial orbit uses its unique representative $0\le j_1\le j_2\le j_3\le\lfloor N/2\rfloor$, with $k_i=2\pi j_i/N$. Its multiplicity is the number of distinct permutations times the two sign choices for every entry other than zero or $N/2$. These multiplicities sum to $N^3$. Each nonzero representative retains the weight $12/N^3$ in (10) and each zero row retains $12/N^4$ from (13). Summing each row before forming either product gives

$$
 \mathfrak m_{N,0}=
 \frac{s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}}
      {c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}} .
$$

The [finite checker](check_finite_ward_endpoints.py) evaluates every operation in 128-bit Arb real-ball arithmetic. It encloses each grid cosine as $\cos(\pi(2j_i/N))$. For (1) it substitutes the closed ball containing both endpoints of $I$ as the constant coefficient of a degree-one Taylor expansion in $m$, with linear coefficient one. Truncation after the linear term propagates the derivative by the ordinary chain rule. The checker verifies strict positivity of every final denominator enclosure. Evaluating at the two rational ends of each root bracket gives strict negative and positive values, respectively. Equation (1) then gives existence and uniqueness. To reproduce with Python and python-flint 0.9.0, run `python3 -B check_finite_ward_endpoints.py` from this directory.

**Passage to positive coupling.** At each fixed tested period the six original rows divided by $g^2$ converge in $C^1(I)$ by [the compact Wilson residue, §1 and (4)](../../b08_physical/determinant/sources/compact_ward_root.md). The continuous reference determinant has a positive minimum on $I$ by [the determinant bound (26)](../../b08_physical/determinant/all_period_reference_determinant.md). Division gives $C^1(I)$ convergence of the quotient. All displayed inequalities have positive slack, including (1) on the compact interval. The minimum of the twelve resulting coupling thresholds is positive. Hence $39$ is the first period among $3\mid N$, $N\ge9$, admitting a root in $I$ in this fixed-period weak-coupling regime. The clover contact at $N=6$ lies outside the reference formula used here. A comparison with the prescribed running coupling $g_N^2=K_0/\log N$ still requires a quantitative coupling threshold.
