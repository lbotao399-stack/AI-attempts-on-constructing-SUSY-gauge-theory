# A subextensive bare-mass anchor for the actual Ward fit at exactly one third period

Take the original periodic-spatial, antiperiodic-temporal Wilson torus, $N=M3^j$, $3\mid N$, volume $V=N^4$, $\beta=4\log N/K$, and the prescribed time $t=N/3$. Fix any bounded real sequence $b_N$ and any fixed $p\ge1$. At the original matched sea and valence mass

$$
                     m_N=-b_N/\beta+c/\beta^p,
$$

for Lebesgue-almost every fixed real $c$ the complete signed mixing projection $\tau_1$, numerator $B=s_2\tau_1-s_1\tau_2$, and fitting determinant $D=c_1\tau_2-c_2\tau_1$ all satisfy

$$
   |\log|\tau_1||+|\log|B||+|\log|D||
                        \le C V\beta^{-1/64}(1+\log\beta)=o(V)        \tag{1}
$$

at all sufficiently large cutoffs. In particular this holds at the actual pole coefficient $b_N=b_{\rm pole}$, $p=2$, including either sign of the fixed second-order displacement outside the exceptional null set. The measured RC fit is defined and nonzero there, with $|\log|\mathfrak m_{N,t}||=o(V)$. The time is the original integer $N/3$ throughout.

**The coefficient at infinity.** Let $P_N(z)$ denote one of the three measurements multiplied by $(Z_z/Z_{\rm g})^k$, with $k=1$ for $\tau_1$ and $k=2$ for $D,B$. Here $z$ is the complex bare mass, and the definition is by the original undivided Berezin polynomial, with no complex normalized measure. Its degree is $6kV-l$ with $l=t$ for $\tau_1$, $l=2t+1$ for $D$, and $l=2t$ for $B$. The [static electric and magnetic calculation](critical_mass_true_ward_leading_polynomials.md) gives a nonzero leading coefficient $a_N$ with $|\log|a_N||=o(N)$. Write $Q_N(z)$ for the monic thermal Pfaffian of the free periodic-spatial, antiperiodic-temporal Wilson matrix on the same finite torus. On the exterior region below consider the function

$$
                H_N(z)=\frac{(z+4)^l P_N(z)}{Q_N(z)^k},
                \qquad H_N(\infty)=a_N .                              \tag{2}
$$

**A connected domain with a small upper logarithm.** Set $r=\beta^{-1/64}$. On the union of $\operatorname{Re}z>r/4$ and $|z+4|>20$, including the point at infinity, (2) is holomorphic and

$$
                 \log|H_N(z)|\le U_N=C V\beta^{-1/4}/r+C N .          \tag{3}
$$

Here and below a zero satisfies every logarithmic upper bound. To prove (3) choose a large fixed $J$ and use the pure gauge probability. The four-direction pure Wilson exponential-energy estimate gives $\Pr(E>JV/\beta)\le\exp[-(J/4-C)V]$ for the original plaquette energy $E$, by the [fixed-fraction stiffness moment](critical_mass_sign_cost.md). On the complement the translated coordinate-tree tiling of that proof changes frames so that the sum over bonds of their adjoint operator distances from identity is at most $C_J V\beta^{-1/4}$. Indeed cubes with sides of order $\beta^{1/4}$ have boundary fraction $O(\beta^{-1/4})$ and each internal comparison word is filled by at most $C\beta^{1/4}$ elementary faces. Averaging its translated chord bounds uses $(E/V)^{1/2}$. The spatial and temporal seam signs are identical in the two matrices. Thus the trace norm of the difference between the actual Wilson matrix and its flat counterpart in this frame is at most $C_JV\beta^{-1/4}$, since a single hop changes only fixed-size blocks.

Interpolate linearly between these two Wilson matrices. Along the interpolation the real Hermitian part at zero mass is nonnegative, by convexity of the two covariant half-Laplacians. Its hopping norm is at most eight, by the eight projected unitary hops and convexity. Hence at $\operatorname{Re}z>r/4$ its inverse norm is at most $4/r$, and on $|z+4|>20$ it is at most $(|z+4|-8)^{-1}$. Integrating the real logarithmic derivative of the determinant and halving gives $|\operatorname{Pf}(CD_z(U))/Q_N(z)|\le e^{C_J V\beta^{-1/4}/r}$ on the good event. The free Pfaffian has no zero on the specified domain by the same inverse bounds.

For bounded $|z+4|\le21$ the complementary two-row numerator on this domain is its Pfaffian times a propagator of norm at most $C/r$ (also on the exterior overlap). The clover, trace and spatial sums cost at most fixed powers of $N$ since the bare clovers are bounded. There $|z+4|^l\le21^{O(N)}$. For $|z+4|>20$ the hopping series supplies the corresponding bound even at infinity: a propagator between the two required time slices has no path shorter than $t$ for an undifferenced mass row and $t-1$ for a differentiated row. Its norm between those slices is at most $C8^h |z+4|^{-h-1}$ with the respective shortest length $h$. The two neighbors of a differentiated row obey the same upper; reverse thermal arcs are longer. These powers exactly pay the factor in (2), with at most $e^{CN}$ left over. Products for $B$ and $D$ use two independent copies of the original single-column integral.

On the discarded pure gauge event the same source estimates apply. Uniformly for bounded $|z+4|\le21$ within the domain, the free Pfaffian is at least $e^{-C V}$ in modulus, independently of $r$. In the right half-plane the flat singular values at momentum $p'$ dominate $W(p')=\sum_{\mu\;\mathrm{axes}}(1-\cos p'_\mu)$ by normality; the thermal grid has no zero momentum, and the normalized sum of $\log^- W$ is uniformly bounded by four-dimensional shell counting. In the exterior part each free singular value is at least $|z+4|-8$. The fieldwise ratio of the two Pfaffians is consequently at most $e^{CV}$ on the bounded part, also on the unbounded part by the ratio $(|z+4|+8)/(|z+4|-8)$. Choose $J$ to absorb this fixed $CV$ cost. These arguments bound each separate normalized column on the good and discarded events, and multiplication gives (3).

**A positive-real-part anchor close to zero mass.** For every disk $B(x,4h)$ in the domain, three circles give

$$
 \sup_{B(x,2h)}\log|H_N|
       \le \tfrac12\sup_{B(x,h)}\log|H_N|+\tfrac12 U_N .             \tag{4}
$$

Starting from infinity, a fixed finite chain of such overlapping disks in the exterior and the positive half-plane gives $\sup_{B(x_0,x_0/8)}\log|H_N|\ge-C(U_N+N)$ at one fixed $x_0>20$. Explicitly one first uses $w=1/(z+4)$, in which $H_N$ is regular at zero and bounded on $|w|<1/20$. Travel along the positive radius to a fixed $0<w_0<1/40$ by disks with the preceding inner disk in the next doubled disk and all quadrupled disks inside $|w|<1/20$. Its neighborhood maps to a fixed neighborhood on the positive real mass axis. The number of additional disks to any fixed positive $x_0$ is independent of $r,N$. Estimate (4) always propagates the previous lower with at most doubling of the logarithmic loss.

Now take $x_{i+1}=15x_i/16$, $h_i=x_i/8$ down to the first $x_i\le2r$. All quadrupled disks lie in the right half-plane of (3); the preceding inner disk lies in the next doubled disk because $x_{i-1}-x_i+h_{i-1}=x_i/5$. The number of steps is at most $C+\log(1/r)/\log(16/15)$. Their loss factor is at most $Cr^{-11}$ since $\log2/\log(16/15)<11$. It follows that some $z_*$ with $|z_*|\le3r$ and $\operatorname{Re}z_*>r$ satisfies

$$
 \log |H_N(z_*)|\ge-C r^{-11}(U_N+N)\ge-CVr .                       \tag{5}
$$

Indeed $\beta^{-1/4}r^{-12}=\beta^{-1/16}\le r$ and $Nr^{-11}=o(Vr)$. The anchor can depend on the polynomial.

**The actual signed reference and the small complex disk.** At zero mass each oriented vacuum is nonnegative. Increasing a real mass from zero to $r$ increases each positive Pfaffian because the inverse has nonnegative real part; pointwise zeros follow by continuity. The good/bad comparison for the vacuum alone in (3) gives $Z_0/Z_{\rm g}\le Z_r/Z_{\rm g}\le Q_N(r)e^{C V\beta^{-1/4}/r}$ for large $N$. On the segment to $z_*$ the free inverse trace norm is at most $CV$: for this positive-real-part segment the free eigenvalue modulus is bounded below by $W(p')$ at every thermal momentum, and $1/W$ has uniformly bounded thermal mean in four dimensions. The same applies to the segment to $r$. Hence $\log|Q_N(z_*)|-\log Q_N(r)\ge-CVr$. The $O(N)$ powers of the bounded $z_*+4$ in (2) cost only $O(N)$. From (5),

$$
             \log\frac{|P_N(z_*)|}{(Z_0/Z_{\rm g})^k}\ge-C V r .     \tag{6}
$$

On the whole disk $|z|\le40r$ there is the matching upper $CVr$ for this logarithm. For each fine history use $A=D_r$, whose inverse has norm at most $1/r$ and trace norm at most $\operatorname{Tr}(W+r)^{-1}\le CV+C/r$. Indeed accretive factorization leaves a contraction between two $(W+r)^{-1/2}$ factors, and the scalar four-dimensional heat-kernel majorant gives the trace estimate. Thus $\|A^{-1}\|_{\rm HS}^2\le (CV+C/r)/r$. If $F_1(z)$ is the comass of the complementary two-row tensor, pairing of the singular amplitudes of the skew Majorana matrix gives

$$
 r F_1(z)\le\det[D_z^*D_z+r^2 I]^{1/4}
                    \le\operatorname{Pf}(C A)\,e^{C V r+C} .          \tag{7}
$$

For the last inequality conjugate inside the determinant by $A^{-1}$. The remaining positive matrix is $(I+(z-r)A^{-1})^*(I+(z-r)A^{-1})+r^2 A^{-*}A^{-1}$. The bound $\log\det X\le\operatorname{Tr}(X-I)$, the trace-norm bound for its linear term and the squared Hilbert–Schmidt bound for its quadratic terms give (7). Integrate against the pure gauge probability and use $Z_r/Z_0\le e^{CVr}$ by integration of the [bounded physical equal-time mass response](signed_mass_vacuum_response.md). The clover sums again cost only powers of $N$. This proves the asserted disk upper for each polynomial. For real $|m|\le C/\beta$ the same signed mass response gives $|\log(Z_m/Z_0)|\le CV/\beta$.

**Real pole-scale masses.** In the variable $w=z/r$ the normalized polynomial in (6) has log upper $CVr$ on $|w|\le40$ and log lower $-CVr$ at some $|w_*|\le3$. The [disk zero-count and Harnack estimate](critical_mass_ward_gram_lower.md), now centering its disk at this $w_*$, gives

$$
 \left|\left\{w\in[-1,1]:\log\frac{|P_N(rw)|}{(Z_0/Z_{\rm g})^k}<-C V r v\right\}\right|
                       \le C e^{-v}\qquad (v\ge1),                   \tag{8}
$$

where the outer bars denote Lebesgue length. One may use concentric disks of radii $8,16,24$ centered at $w_*$: the innermost contains the measured real interval, Jensen counts the zeros on the middle disk by $CVr$, and removing their Blaschke factors gives a zero-free Harnack lower on the inner disk. Hölder on the product of their normalized reciprocal distances and the uniform integrability of $|w-a|^{-1/2}$ on the real interval give (8), including for complex $w_*$. No sign assumption is made at the anchor.

For $|c|\le C_0$ and $w=(-b_N/\beta+c/\beta^p)/r$, the affine Jacobian from $w$ to $c$ is $r\beta^p$. Take $v=(p+3)\log(2+\beta)$. The exceptional lengths in $c$ are summable along $N=M3^j$. Borel–Cantelli, the three polynomials, and a countable exhaustion in $C_0$ prove (1) after restoring the actual $Z_m$. Their thermal reality and bounded full-profile upper are also direct from the [original signed transfer amplitudes](critical_mass_full_current_spatial_profile.md). These lower estimates establish a real, subextensive anchor for the actual fitting functions at the prescribed physical time. They give no opposite signs or real crossing of the Ward numerator.
