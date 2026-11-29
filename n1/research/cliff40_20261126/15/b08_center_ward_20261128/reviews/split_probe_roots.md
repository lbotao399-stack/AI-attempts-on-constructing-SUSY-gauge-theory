# Electric and magnetic Ward masses at the full compact root

For $N=39,42$ let $m_{*,N}$ be the [unique zero of the full supercurrent Ward quotient](finite_ward_endpoints.md). Use the same canonical Wilson mass interval, action, currents and two projections, changing only the probe to the electric or the magnetic part of $\chi$. At all sufficiently small positive fixed $g$ the original three signed compact expectations give

| $N$ | $10^6\mathfrak m^{\chi^E}_N(m_{*,N})$ | $10^6\mathfrak m^{\chi^B}_N(m_{*,N})$ |
|---|---|---|
| 39 | $(-39,-38)$ | $(51,52)$ |
| 42 | $(-30,-29)$ | $(39,40)$ |

Consequently neither period has a common zero of the three probe prescriptions. At period $39$ the magnetic prescription stays positive on the entire cap. At $42$ the three unique simple zeros have the strict bare-mass ordering $m_{*,42}^{\chi^B}<m_{*,42}<m_{*,42}^{\chi^E}$. The rational brackets for all three prescriptions are

| $N$ | $10^9m_{*,N}^{\chi^E}$ | $10^9m_{*,N}$ | $10^9m_{*,N}^{\chi^B}$ |
|---|---|---|---|
| 36 | no zero | no zero | no zero |
| 39 | $(-322193,-322192)$ | $(-360841,-360840)$ | no zero |
| 42 | $(-236107,-236106)$ | $(-265249,-265248)$ | $(-303903,-303902)$ |

**Calculation.** In the [finite-period determinant, (11)–(15)](../../b08_physical/determinant/all_period_reference_determinant.md), $p,a,r,x,y,z,E,B$ are the mode weight, scalar and energy factors, the three image functions, and the electric and magnetic clover strengths. Restrict the **source** plane in the original 36-pair contraction to contain time or to be spatial. With the common weight $p$ suppressed, the six undifferentiated rows are

| sink and projection | $\chi^E$ | $\chi^B$ |
|---|---|---|
| $c_1$ | $-Eaz$ | $Baz$ |
| $c_2$ | $Ex+Bry$ | $Bx+Bry$ |
| $T_1$ | $Ex$ | $Bry$ |
| $T_2$ | $-Eaz$ | $0$ |
| $S_1$ | $-Ex+Bry$ | $Bx-Bry$ |
| $S_2$ | $Eaz$ | $Baz$ |

Indeed the complete electric/magnetic mixed Gram contraction against the spatial fermion entry in either $c_2$ column is $Bry$. Right multiplication by $\gamma_0$ in $S_0$ gives its two opposite signs in $S_1$. The [exact verifier](check_split_probe_roots.py) multiplies each Clifford word in its original order, projects all six plane indices onto each of the two source sets, and checks the twelve displayed polynomials. At spatial momentum zero use the separate harmonic data (12)–(13) of the same reference. These give the undifferentiated primitive columns in [the compact residue, (6)](../../b08_physical/determinant/sources/compact_ward_root.md) with its finite-time temporal and scalar entries.

Take the original centered differences of $T_i,S_i$ before summing the finite spatial grid. For each projected probe, form its own determinant and numerator after summation. One 128-bit Arb interval jet on the complete mass cap gives strictly positive determinants and
$$
 \frac{97}{100}<\partial_m\mathfrak m_{N,0}^{\chi^E},
 \ \partial_m\mathfrak m_{N,0}^{\chi^B}<\frac{104}{100}
 \qquad (N=36,39,42).
$$
For each missing root in the second table the quotient is strictly positive at $-1/2592$. Each listed pair of bracket ends gives opposite strict signs. The first table evaluates both split quotients on the entire closed bracket of the full root, including both rational ends. Run `python3 -B check_split_probe_roots.py` beside the two preceding checkers with python-flint 0.9.0 and SymPy.

The three original probe rows converge in $C^1$ on the compact mass cap at each fixed period by [the compact residue, §1 and (4)](../../b08_physical/determinant/sources/compact_ward_root.md). Hence these strict inequalities and brackets persist simultaneously for all sufficiently small positive $g$. The first table measures the finite-period splitting in the same theory. H4 at the prescribed running coupling requires a bound as the period tends to infinity.
