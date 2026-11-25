# Observing the original lowest physical quartet in two separated balls

On the physical torus keep the unshifted Dirac operator $D$ of either native law, with physical curvature $F$. Let $f,h$ be the two fixed nonnegative continuum profiles of the [separated chiral mass susceptibilities](raw_quartet_mass_comparison.md), each positive on a ball. For the positive-to-negative chiral block of the inverse at an invertible field (or the other orientation), let $s_1$ be the smallest physical singular energy. There is a fixed constant determined by the supports, profiles and period such that

$$
        \frac1{s_1}\le
        e^{C(1+\|F\|_\infty)}
        \left[1+\|\sqrt f\,D^{-1}\sqrt h\|_{\rm op}\right].           \tag{1}
$$

There is no assumption on the second singular energy or on overlap of the two least chiral singular vectors. This bound uses the genuine periodic physical inverse throughout.

**A first-order inhomogeneous inequality.** For every $H^1$ spinor $u$ of either chirality and every fixed nonempty ball $B$,

$$
 \|u\|_{L^2(T^4)}
     \le e^{C_B(1+\|F\|_\infty)}
                 \big[\|u\|_{L^2(B)}+\|Du\|_{L^2(T^4)}\big].         \tag{2}
$$

To prove it, work on the fixed physical Euclidean annulus of the [kernel estimate](continuum_quartet_profile_lower.md) in radial gauge. Use the self-adjoint Clifford convention for the geometric Dirac operator (multiplication of the original skew Dirac operator by $i$ does not change its norm). In the radially parallel spin frame, with $v=\log r$ and the spinor multiplied by $r^{3/2}$, the conformal polar identity for the Euclidean Dirac operator is $rD=c(e_r)(\partial_v+\mathcal D_{S^3,A(v)})$ up to the unitary Clifford convention and the conjugating radial powers. The angular operator here is the self-adjoint spherical Dirac operator on the radially identified sphere spinors twisted by the angular connection. The polar identity follows by taking an orthonormal frame $e_r,r^{-1}e_j$ with the angular frame on the unit round sphere: the three spin-connection radial corrections give $3/(2r)$ before the $r^{3/2}$ conjugation. All fixed powers of $r$ are bounded above and below on the annulus. In this frame the derivative of the angular operator in $v$ is Clifford multiplication by the radial curvature contraction in the angular directions. Its operator norm is at most $C_b\|F\|_\infty$, with $b$ the annular radius used in the kernel estimate.

For a smooth compactly supported cylinder spinor $z$ and the same strictly decreasing strictly convex radial weight $\phi$, let $T(v)=\mathcal D_{S^3,A(v)}-\tau\phi'(v)I$ in the following calculation. Integration by parts in the fixed angular Hilbert space gives

$$
 \|(\partial_v+T(v))z\|_2^2
 =\|\partial_v z\|_2^2+\|T(v)z\|_2^2
  +\tau\!\int\phi''|z|^2-\int\langle z,(\partial_v\mathcal D_{S^3,A(v)})z\rangle .
$$

Thus its left side dominates $c_b\tau\|z\|_2^2$ for $\tau\ge C_b(1+\|F\|_\infty)$. Apply this to the conjugated radial cutoff times $u$. The Dirac derivative hitting that cutoff is bounded multiplication. Since the conjugated derivative hitting $u$ is precisely the actual $Du$, its contribution on the compact annulus costs at most $e^{C_b\tau}\|Du\|_2$ after division by the minimum weight on the inner target. The inner cutoff term costs $e^{C_b\tau}\|u\|_{B_b}$ and the outer term costs $e^{-c_b\tau}\|u\|_2$ by strict decrease from $2b$ to $3b$. Including the inner ball yields

$$
 \|u\|_{B_{2b}}\le
 e^{C_b\tau}\,[\|u\|_{B_b}+\|Du\|_2]+e^{-c_b\tau}\|u\|_2 .
$$

For a unit spinor join a ball of fixed positive mass to the observation ball by a fixed-length chain. Apply this inequality successively to the ball norms plus $\|Du\|_2$. At each step take $\tau$ a sufficiently large fixed multiple of $1+\|F\|_\infty$ to absorb half the previously obtained lower in the outer error. This proves (2) by the same finite iteration as for a zero mode. Density gives all $H^1$ inputs.

Write $K$ for the chosen physical inverse chiral block. Use (2) on $Kv$ and a ball where $f$ is bounded below. Taking the supremum over unit inputs gives $\|K\|\le e^{C(1+\|F\|_\infty)}(1+\|\sqrt f\,K\|)$. Now $\|\sqrt f\,K\|=\|K^\dagger\sqrt f\|$. Apply (2) in the other chirality to $K^\dagger\sqrt f\,v$ using a ball on which $h$ is bounded below; its Dirac residual has norm at most $\|\sqrt f\|_\infty\|v\|$. This gives (1). In particular the constants can be chosen independently of all flat boundary phases if the same phase is used for the operator and tests.

**First quartet versus fixed physical observations.** Let $R_4$ denote the normalized [fieldwise maximal four-row integral](first_quartet_inverse_moment.md) at any fixed $t>0$. Let $C_{f,h}$ be one plus the sum of the three true normalized continuum susceptibilities for the signs $(-,+),(-,-),(+,+)$ at the fixed disjoint profiles; include the orientation of $D^{-1}$ compatible with the first pair. Then at every coupling, with constants independent of the cutoff and using the original massless vacuum denominator,

$$
           e^{-C_{f,h,t}'N^2} R_4\le C_{f,h}\le C''_{f,h,t} V R_4 .
                                                                    \tag{3}
$$

On invertible fields the mixed susceptibility density divided by the true vacuum density is one half the squared Hilbert–Schmidt norm of the separated mixed inverse. It dominates one half the squared operator norm in (1). Since $\|F\|_\infty\le C a^{-2}$ uniformly in the original hard domain, this yields the first inequality there after adding the vacuum scalar. For its upper take an even smooth rapid physical multiplier $S$ equal to one at zero, obtained by a unit-mass compact time cosine average with propagation strictly smaller than the support separation. The [separated support identity](one_sided_physical_source.md) gives $\sqrt f\,K\sqrt h=\sqrt f\,K S\sqrt h$ exactly. The unrestricted fine counting bound at physical energy $L$ is at most $CV(1+aL)^4$, implying $\|S\|_{\rm HS}^2\le CV$ uniformly for large cutoffs by rapid physical decay. Hence the squared separated Hilbert–Schmidt norm is at most $CV/s_1^2$.

On a complex four-dimensional kernel of one chirality the corresponding same-chirality susceptibility is comparable to $a^2\mathcal W'(D)$ within factors $e^{-C N^2}$ and a fixed constant by the [continuum kernel Gram inequality](continuum_quartet_profile_lower.md). On a balanced four-dimensional kernel the mixed susceptibility has one quaternionic evaluation Gram on each of the two chiral kernel lines. Each physical scalar is bounded below by $e^{-C N^2}$ by (2) and above by the profile sup norm. Their positive product, times the same fine factor $a^2\mathcal W'(D)$, yields the identical comparison there. All four-row insertions vanish at higher kernels. The same-chirality contributions vanish on invertible fields. This proves (3) pointwise before integration, in particular with an arbitrary nonnegative gauge spectator on both sides in the unnormalized inequalities. The added one there refers to the restricted vacuum contribution.

Finally the [fixed raw quartet approximation](raw_quartet_mass_comparison.md) with $H(N)=\exp[(\log N)^2]$ provides fixed finite lists of smooth unfiltered physical rows in disjoint neighborhoods realizing all these signs with raw positive four-gluino observables. Write $C_{\rm raw}$ for one plus the sum of those three normalized raw observables. On every physical logarithmic trajectory, for all sufficiently large native refinements $3\mid N$,

$$
             e^{-C N^2}R_4 \ \le\ C_{\rm raw}\ \le\ C' R_4 .         \tag{4}
$$

The lower uses the finite-list comparison for the integrated continuum susceptibilities and $\log H(N)=o(N^2)$. For the upper, each raw four-field term is a bounded physical multilinear coefficient: on invertible fields its modulus is at most a fixed multiple of $\mathcal W(D)s_1^{-2}$ and on four-dimensional kernels at most a fixed multiple of $a^2\mathcal W'(D)$. There are only finitely many such terms, with physical row norms fixed. The hard-curvature estimate in (3) controls the relative scale in (4); a cutoff-independent relative constant and the absolute boundedness of $R_4$ require further information.
