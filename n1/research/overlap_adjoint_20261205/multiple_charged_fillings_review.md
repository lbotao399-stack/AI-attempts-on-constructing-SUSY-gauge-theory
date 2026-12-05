# Independent review of simultaneous charged fillings in massless vacuum units

Reviewed `multiple_charged_fillings.md`, Git blob `a8214786a10319aa04a1a0709fc7c44c65355ee5`, SHA-256 `b3a51406125049684275693efd040363ecb87afd2507cc1c2558ad7f6344c5f4`. I checked the localized cubical charge, the one-sided Wilson contour formula of `charged_fillings_vacuum_units.md`, the original physical terminal source factor and the new real-ray lower bound.

1. For disjoint incident cube sets $R_i$, a cube affected by a chosen mask contains no edge of any other chosen mask. In particular the varied plaquettes do not overlap. Replacing just mask $i$ leaves all charges outside $R_i$ equal to those of the common neutral reference. Each mixed field is on the closed plaquette collar; on a contributing exterior with positive fixed weights the reference has strictly positive affected weights because $E_{R_i}\le\eta$. For the integrated assertion it suffices to take positive-weight outgoing fields. Two reference fillings of a single mask, inserted into the same other reference configuration, give an integer signed local difference bounded in modulus by $2\eta/(9\pi^2/5)<1$, so the low baseline integral on that mask is unique. If each individual hybrid changes index, each contributes at least $9\pi^2/5-2\eta$ in Wilson energy above the reference, irrespective of its sign. The increments add over all masks; a zero net index does not remove the summed cost. At fixed $N$ the masks are finite in number and the index is continuous with integer values on the closed gapped collar. Existence of a common reference is tested with a positive minimum singular-value bound, a continuous marked-contour supremum and closed energy conditions. Compact projection gives measurability.

2. The $M$ variable links may share endpoints. The squared Hilbert–Schmidt norm of the incoming operator restricted to their union of endpoints is at most $A^2 M$ by the given column bounds, even when some endpoints appear repeatedly. The Wilson difference is supported on that union. Its rank is at most $24M$ and its norm at most $C\delta$ uniformly on $|z|\le2$ for the common complex ray, since the displacements in each oriented shift sit in distinct site blocks. The reference contour gap and Neumann inversion bound the outgoing resolvent on this disk. Factoring the contour integrand at the support projections into two Hilbert–Schmidt operators gives the stated trace norm $C_A M\delta$. The factor $r t AN$ in the arbitrary-outgoing upper bound stays bounded at fixed $A,r$, for any outgoing terminal tree paths or exact singularities. These arguments need no inverse on an outgoing vacuum field.

3. The continued fine matrix $CD(z)$ is skew by the identity theorem applied entrywise from the real segment, so its Pfaffian is single-valued holomorphic. The determinant-ratio bound gives $|f(z)|\le B=\exp(C_A M\delta)$ for the normalized Pfaffian, with $f(0)=1$ and nonnegative real values on the test interval in the original orientation. For $n=2+\lceil\log_2 B\rceil$ the equispaced Lagrange nodes have spacing $1/[4(n-1)]$. At zero their absolute weight sum is bounded by

$$
[2(n-1)]^{n-1}\sum_{i=0}^{n-1}\frac1{i!(n-1-i)!}=
\frac{[4(n-1)]^{n-1}}{(n-1)!}\le(4e)^{n-1}.
$$

The Cauchy interpolation remainder on $|z|=3/2$ has factors $|s_i/(z-s_i)|\le1/2$ and the contour factor $\int |dz|/(2\pi |z|)=1$. Its absolute value is at most $B2^{-n}\le1/4$. Therefore some node has value $a\ge(3/4)(4e)^{1-n}$. The real derivative bound $2B$ and a subinterval of length $a/(8B)\le1/8$ on one available side give an integral at least $3a^2/(32 B)$. This proves the exponential lower bound with a constant independent of $M$ and permits zeros on the real ray.

4. In the joint real exponential coordinates of dimension $3M$, let the coordinate cube be $K$. Positivity and substitution give $\int_K f(sv)\,dv=s^{-3M}\int_{sK} f(w)\,dw\le4^{3M}\int_K f(w)\,dw$ on the test interval. Averaging the ray lemma on $K$ now gives the claimed product-volume lower bound, after restoring $p(U_0)$ and the uniformly positive local Haar density per link. This controls the actual denominator even if $M/\beta$ is arbitrarily large. The denominator is the unmodified ordinary fine vacuum integral over the same exterior, while the upper numerator contains the complete terminal insertion.

5. The affected plaquettes have reference total energy at most $J\eta$ and each changes in chord by at most $C\delta$. Summing the squared-chord increments gives $\beta |\Delta E|\le C\sqrt{\beta M J\eta}+CM$ on the lower cube. All affected convolution values there have a fixed strictly positive lower bound eventually; the outgoing numerator uses their global supremum. The common unaffected factors can be multiplied back before integration, with zero exterior weights contributing zero to both sides. The fixed-exterior estimate follows with upper exponent

$$
-J\beta(9\pi^2/5-2\eta)+(3M/2)\log\beta+C_A M+C\sqrt{\beta M J\eta}.
$$

The upper numerator and lower denominator compare to the very same $p(U_0)$ regardless of which admissible reference witnesses the exterior event. Integration followed by the union bound costs at most $(4N^4 C^{m_N})^J/J!$ choices at fixed $J$. Since $M\le J m_N$, every error divided by $J\log N$ tends to zero uniformly in $J$. The three leading per-mask contributions are $4$, $-27/5$, and at most $3\alpha/2$. Their sum is $-7/5+3\alpha/2$. Summation over $J\ge h$ gives the stated factorial tail in units of the actual massless $Z_0$, without requiring that the common-reference condition be inherited by subfamilies.

I accept (1) for the stated marked, jointly fillable exteriors and the stated nonnegative physical source domination. The complement of this class remains unbounded by this result.

Signed independently by OpenAI Codex, `/root/fine_gap_review`, 2026-12-05.
