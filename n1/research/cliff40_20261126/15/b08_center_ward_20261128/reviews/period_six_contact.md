# The period-six clover contact and the first admissible Ward root

The [physical prescription, §1](../../b08_physical/determinant/sources/terminal_ward_root_stability.md) starts at $3\mid N$, $N\ge6$, with $t=N/3$. At $N=6$ the full compact reference determinant $\delta_{6,0}$ and Ward quotient $\mathfrak m_{6,0}$ satisfy, throughout the bare Wilson mass interval $I=[-1/2592,1/2592]$,

$$
 -431<10^6\delta_{6,0}<-427,\qquad
 152<100\mathfrak m_{6,0}<156,\qquad
 384<100\partial_m\mathfrak m_{6,0}<401 .
 \tag{1}
$$

In particular the determinant has the opposite sign to its value at every prescribed $N\ge9$. Together with the [finite-period enclosures](finite_ward_endpoints.md), period $39$ is the first prescribed period admitting a bare mass in $I$ that solves the full compact supercurrent Ward equation, at all sufficiently small positive fixed couplings.

**Time-one term.** At $N=6$ the centered current differences use time separations $1$ and $3$. In the untransformed nonzero four-momentum term of [the compact Fourier formula (4)](../../b08_physical/determinant/sources/compact_ward_root.md), put $x=\cos k_0$. The diagonal electric covariance on plane $(0i)$ is

$$
 \frac{3\cos^2(k_i/2)}{2}
 \frac{1-x^2+(1-\cos k_i)(1+x)}{1+w-x},\qquad
 w=\sum_{i\,{\rm spatial\ axes}}(1-\cos k_i).
$$

Polynomial division in $x$ gives the quotient $x+1+w-(1-\cos k_i)$. The Fourier coefficient of $x$ at separation one is $1/2$, so the contact contributed by this polynomial is $3\cos^2(k_i/2)/4$. Off-diagonal electric entries have numerator of degree at most one in $x$ and their quotient has zero time-one coefficient. Magnetic entries contain no temporal numerator. The mixed entries contain $\sin k_0$ times the periodic resolvent and are retained. At spatial momentum zero the four-dimensional zero mode is omitted and the harmonic contribution $\delta_{AB}/N$ is added for oriented clover planes $A,B$ as in (4).

**Finite proof.** The [checker](check_period_six_contact.py) constructs each clover curl and its six-by-six Gram matrix on the complete periodic temporal grid. It transforms this matrix at separations $1,2,3$ and contracts with the Wilson inverse on the opposite spatial momentum and the independent antiperiodic temporal grid. The spin trace of a Clifford word is four times its sign if every generator occurs an even number of times, otherwise zero. This evaluates both original projections against the full clover probe. The signed spatial permutation multiplicities sum to $6^3$. The Fourier factors $1/N$ at each temporal sum and $1/N^3$ for the spatial average are explicit. The Wilson denominator in the fermion sum is
$$
 (1+m+w-\cos k_0)^2+\sin^2 k_0+
       \sum_{i\,{\rm spatial\ axes}}\sin^2 k_i .
$$
The six rows and their quotient are evaluated with 128-bit Arb balls and their first mass derivatives on a single closed interval enclosing $I$. The checker verifies (1). Deleting precisely the displayed time-one contact in the same calculation gives a positive determinant throughout $I$. A second execution at $N=9$ gives $26357147<10^8\mathfrak m_{9,0}(-1/2592)<26357148$ with a positive determinant, in agreement with the pole calculation. Reproduce with python-flint 0.9.0 and `python3 -B check_period_six_contact.py`.

The [fixed-period compact residue, §1](../../b08_physical/determinant/sources/compact_ward_root.md) gives $C^1(I)$ convergence of the six rows divided by $g^2$, including the time-one Fourier coefficient. Thus (1) persists with $\delta_6/g^4$ and the original interacting quotient for all sufficiently small positive $g$. Taking the minimum with the finite set of thresholds in the [periods 9–42 calculation](finite_ward_endpoints.md) gives one positive coupling interval for the first-root assertion. Its relation to $g_N^2=K_0/\log N$ remains open.
