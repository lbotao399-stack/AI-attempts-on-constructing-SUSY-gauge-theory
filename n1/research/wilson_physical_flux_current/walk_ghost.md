# An improved spinor variation on the original Wilson measure

Keep the compact links, action, adjoint Majorana integration, spin structure, and finite Ward source algebra of [the original construction](../stage30_20261124/wilson/ward/current_and_ward.md). The following is a different test variation of that same measure. Its time-vector square has an arbitrarily accurate soft-mode time derivative on the free spatial gauge sector. The interacting Ward identity contains an additional explicit insertion.

Write $T_i$ for forward spatial transport of an adjoint field back to its base and $T_i^\dagger$ for backward transport. The self-adjoint spatial averaging operator $P$ and the directional second difference $X_i$ are
$$
 P=\frac16\sum_{j\,\mathrm{spatial\ axes}}(T_j+T_j^\dagger),
 \qquad X_i=(2-T_i-T_i^\dagger)/4 .
$$
Both have norm at most one in the supremum of the pointwise invariant color norm, on every compact gauge field. For $0\le u\le1$ set $w=u(1-u)$ and $r=6w/(1+6w)$. For nonnegative integer $n$ take the finite polynomial
$$
 p_n(P)=\int_0^1\left[(1-r)
       \sum_{k=0}^{n-1}r^k P^k+r^nP^n\right]du.
$$
It is a convex combination of spatial walk lengths from zero through $n$. At $n=0$ it is the identity. For the electric planes replace the original clover by
$$
 F^{(n)}_{0i}=\left(\sum_{j=0}^n X_i^j\right)p_n(P)F_{0i},
 \qquad F^{(n)}_{i0}=-F^{(n)}_{0i}.
 \tag{54}
$$
Keep the magnetic clovers. Powers of the two covariant operators are applied in the displayed order. Only the gluino part of the odd transformation changes:
$$
 Q_\xi^{(n)}U=Q_\xi U,\qquad
 Q_\xi^{(n)}\lambda=-g^{-1}\gamma(F^{(n)})\xi .
$$
All paths in (54) transport the curvature back to the gluino site. The ghost profile is evaluated at that site. Relative to the original clover, the extension uses at most $2n$ spatial steps and retains the original time support.

**Nonperturbative identities.** The Haar divergence of the link variation is unchanged; the gluino shift is independent of the gluino, so its Berezin divergence vanishes. Equation (21) of the original construction holds for $Q_\xi^{(n)}O$ with the original bare $S_\mu$ and with its exact local defect $B(x)$ replaced by
$$
 B(x)+\gamma(F^{(n)}-F)^A(D_W\lambda)_A(x).
 \tag{55}
$$
Here the two adjoint factors are contracted with the original invariant color metric. The additional term follows by applying the new gluino shift to the original quadratic Majorana action; the link variation, including the cubic source, is unchanged. In particular for separated sources independent of the changed gluino coordinate the new term is a gluino equation-of-motion insertion, with contacts fixed by differentiating the source. Berezin integration by parts gives exactly that changed contact, even at a background where $D_W$ is singular. The ordered two-ghost identity (39) holds with both derivations and their action variations replaced throughout. The endpoint computation in [(49)](time_ghost.md) applies verbatim on spatial gauge functions with $F^{(n)}_{0i}$ in the curvature term. The projected endpoint gluino bilinear is still a pure gauge variation there.

**Time derivative on the free massless gauge shell.** For the transverse modes of (53) the symbol of $P$ is $z=1-q/6$, that of $X_i$ is $x_i=\widehat k_i^2/4$, and $0\le q\le12$. The inverse of the temporal dispersion factor is the positive integral
$$
 \frac{E}{\sinh E}=\int_0^1\frac{du}{1+q u(1-u)},\qquad
 E=2\operatorname{arsinh}(\sqrt q/2),
$$
with value one at $q=0$. Integration after centering $u$ at $1/2$ gives this identity. At each $u$, $1/(1+wq)=(1-r)/(1-rz)$. Subtraction of the finite walk polynomial gives exactly
$$
 (1-r)\sum_{k=0}^{n-1}(rz)^k+(rz)^n-\frac{1}{1+wq}
 =(rz)^n\frac{wq}{1+wq}.
$$
Since $r\le3/5$, $|z|\le1$ and the inverse dispersion is at least $1/4$, the relative error of $p_n(z)$ against $E/\sinh E$ is at most $3(3/5)^n$. The $i$th multiplier of half the improved time-vector square relative to $\partial_t$ is
$$
 (1-x_i^{n+1})\,p_n(1-q/6)\,\frac{\sinh E}{E}.
 \tag{56}
$$
Its difference from one in absolute value is bounded by $x_i^{n+1}+3(3/5)^n$. For $n=\lceil(\log N)^2\rceil$ and every fixed $\delta>0$ this is smaller than any inverse power of $N$ on $x_i\le1-\delta$, including soft physical momenta on a fixed-size box. Taking a transverse projection preserves the norm estimate on the tested components when all their multipliers obey the bound. The periodic checkerboard example in (53) still vanishes at $x_i=1$. Equation (56) concerns solutions of the quadratic gauge equation.

**Classical locality on smooth compact fields.** Write $a$ for the spacing. Suppose $h=F_{0i}/a^2$ has covariant centered second differences $(T_j+T_j^\dagger-2)h$ bounded by $Ca^2$ in each spatial direction. This holds for the clover sampled from a smooth connection with bounded derivatives on a fixed compact region, by Taylor expansion after parallel transport. Then $\|X_i h\|_\infty\le Ca^2/4$ and $\|(P-I)h\|_\infty\le Ca^2/2$. Telescoping gives $\|P^k h-h\|_\infty\le k\|(P-I)h\|_\infty$. The mean number of steps under $p_n$ is at most $\int_0^1 6u(1-u)du=1$. Using the two contraction bounds in (54) without commuting them gives
$$
 \|F^{(n)}_{0i}/a^2-h\|_\infty\le Ca^2(3n+2)/4 .
$$
On $a=1/N$ the physical radius and this error both tend to zero for the single growing sequence above. This smooth-field argument imposes no support restriction on the original path integral.

On an arbitrary compact field the original four temporal leaves also factor through the outgoing, tangential central velocity and the covariant endpoint average. The exact spatial curvature commutator in the deformed square and its projected norm bound are derived in [the noncommuting calculation](ghost_momentum_review.md#exact-non-abelian-link-average-and-curvature-error).

**Full interacting finite-matrix calculation.** On $g^2=K_0/\log N$, retaining all doubled electric labels through $L=\lceil A_D\beta\rceil$ still approximates each normalized term of the improved first and second Ward identities by $C_DN^{-D}$ for every fixed $D>0$ and the fixed local polynomial sources of [(35)](ward_compression.md). In fact $P^k$ is an average of unitary adjoint transports, and the sum of absolute path coefficients of every $X_i^j$ is at most one. Thus the entire coefficient sum in (54) is at most $n+1$. Varying a path marks one of its at most $2n$ steps and introduces a fixed number of endpoint matrices. At fixed variation order, the coefficient norm sum grows by at most a fixed polynomial in $1+n$, besides the original powers of $g$, $1/g$ and site sums.

Each term may keep its unbroken spatial transports as whole matrices of norm one. Only a bounded number of their ends or breaks are contracted with gluino rows. The two temporal fundamental legs of any new electric leaf remain at adjacent sites; the long transports lie on a single spatial slice. Thus the length of the parity paths, the number of charged slabs, the site spins at their cuts and the number of coherent rows in (36)–(38) are bounded independently of $n$. Coincident rows are taken together before applying the relative coherent bound. Summing (38) over paths therefore costs only the stated polynomial in $1+n$, absorbed by the same logarithmic cutoff prescription. This controls evaluation on the original interacting measure with all local source contacts. The estimates do not force the remaining Wilson breaking term to vanish.

[Independent mode and smooth-field proof](ghost_momentum_review.md) · [Independent charged-source calculation](walk_ghost_review.md) · [Fermion pole test](ghost_poles.md)
