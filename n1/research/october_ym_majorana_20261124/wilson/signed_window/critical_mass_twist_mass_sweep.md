# A shrinking negative Wilson mass interval from the twist Chern character

For Li Botao, OpenAI Codex. On compatible cubic periods $V=N^4$, $\beta=4\log N/K$, fix $K>0$ and real sea and valence margins $0<b_{\rm sea},b_{\rm val}<b_{\rm pole}$. There is a fixed $A>0$ such that, with

$$
                 \delta=A\sqrt{\log\beta/\beta},
$$

an event of weight tending to one in every original signed sea $-b_{\rm sea}/\beta\le m_{\rm sea}\le0$ has a real valence mass $w\in[-\delta,-b_{\rm val}/\beta]$ where $\sup_z s_{\min}(D_{w,z})\le(1+4\pi)/N$. Here $z$ ranges over all four flat unitary spin twists. For each such prescribed sea sequence there is one deterministic $w_N$ in this interval for which the original signed weight of the event with upper bound $(2+4\pi)/N$ is at least

$$
                         \frac{1-o(1)}{2+N\delta}
$$

simultaneously at all sixteen real sea seams. The pure measure obeys the same conclusion. The scale $\delta$ is measured in the original dimensionless bare mass.

**Sparse geometry at the shrinking cutoff.** Take the hot adjoint chord threshold $\varepsilon=c_0\delta$ in [the local square bound (1)](critical_mass_sparse_twist_index.md), with absolute $c_0>0$ sufficiently small. A hot face has fundamental defect at least $\rho=\varepsilon^2/8$. Indeed the adjoint chord of a fundamental eigenangle $r$ is $2|\sin r|$. Write $B$ for the six-site-radius enlargement of the hot faces. Choose $A$ sufficiently large below. With weight tending to one, there are at most $V\beta^{-50}$ hot faces, $E/V\le\beta^{-1/2}$, and every component under adjacency distance $10R$ has at most $h=\lceil\beta/\log\beta\rceil$ hot faces. We use $R=D\beta/\delta^2$ with a fixed sufficiently large $D$; in particular $R\le\beta^3$ eventually.

For clarity the probability bounds at this changing threshold can be obtained directly from [the signed plaquette exponential bound](critical_mass_subpole_curvature_clusters.md). Among $j$ specified rough faces, at least $j/2$ have a common transfer direction. Tilt their defects with coefficient $\beta/2$ rather than $\beta-1$; the electric estimate costs at most $2^{3j/2}$. Its scalar supremum is at most $e^{\beta j}$, harmless when transporting the estimate to the positive common lift for $j\le\eta\beta$ with fixed sufficiently small $\eta$. Markov then bounds the lifted simultaneous rough probability by $C^j e^{-\beta\rho j/4}+Ce^{-c\beta^2}$; for one face use $e^{-\beta\rho/2}$. These constants are independent of $\rho$. Increasing $A$ makes the one-face mean $o(\beta^{-50})$. A connected set of $j=h+1$ faces has a depth-first tree traversal of at most $2j$ steps, with at most $CR^4$ choices per step, and $6V$ choices of starting face. Since $\log V=K\beta$, $\log(CR^4)\le13\log\beta$ eventually, and $\beta\rho/4=(c_0^2A^2/32)\log\beta$, a further fixed increase of $A$ makes the union bound tend to zero. The term $e^{-c\beta^2}$ still dominates the full enumeration. The same estimates hold in the pure law. The original signed and positive comparison laws differ in total variation by $Ce^{-c'\beta^2}$, uniformly on the sea interval. The energy bound follows from its mean $O(V/\beta)$.

**One flat connection throughout the mass interval.** On such a field fix the [adapted site frame](critical_mass_sparse_twist_index.md) on the $2R$ collars of the components. These collars are disjoint and each component fits in a torus chart of diameter at most $C h R=o(N)$. Freeze this frame, its twist-dependent site gauges and its twist-independent transition matrices for the whole variation of the real mass $u\in[-1,-\delta]$. Put $H=\gamma_5D_{u,z}$ in that frame. Each $W_\mu=N\partial_{\theta_\mu}H$ has norm at most $Ch\le C\beta$ and vanishes inside the radius-$R$ collars away from their boundary. Also $\partial_u H=\gamma_5$ has norm one.

At every $u$ in this interval the same local square estimate at $-1$ and mass perturbation of size at most $1-\delta$ give

$$
                 H^2+C'\mathbf1_B\ge (\delta^2/8)I .
$$

Consequently $L=\mathbf1_{[-\delta/8,\delta/8]}(H)$ has rank at most $12|B|$ at each parameter; no family of intermediate spectral gaps is needed. At $u=-1$ the same rank bound holds through the larger fixed cutoff $1/8$, by the square estimate at $-1$ itself. For an eigenvector at energy $|v|\le\delta/8$ the inverse of $H^2+C'\mathbf1_B-v^2$ has norm $O(\delta^{-2})$. Exponential conjugation by graph distance with slope $c\delta^2$ costs at most half its spectral lower. At the endpoint $u=-\delta$ this yields

$$
  \|W_\mu L\|\le C h\sqrt{12V}\,\delta^{-2}e^{-c\delta^2R/2}
                                 \le N^{-10}.
$$

Choose $D$ large relative to $K$ before the limit. The polynomial factors here are absorbed by $e^{-cD\beta/2}$.

**Mass transgression.** Use a smooth scalar $f$ that equals the negative step on the spectrum outside $(-\delta/8,\delta/8)$ and takes values between zero and one there and inside. Give it a fixed smooth outer cutoff equal to one on the common spectral interval of all the $H$. It can be chosen with Fréchet derivative bound $\|df_H(X)\|\le C\delta^{-1}\|X\|$, uniformly in the dimension. Indeed the derivative of its scalar transition is a rescaling of one fixed smooth compactly supported derivative, plus the fixed outer cutoff derivative. Thus $\int |t|\,|\widehat f(t)|\,dt\le C/\delta$, and the differentiated Fourier exponential integral gives the assertion. Set $F=f(H)$ with this same function on the whole cylinder of masses and twist angles. For the full exterior differential on that cylinder,

$$
        d\operatorname{Tr}[F(dF)^4]=\operatorname{Tr}[(dF)^5].
 \tag{1}
$$

At each parameter insert $I=L+(I-L)$ at each of the five cyclic matrix positions in the trace on the right. Every derivative of $F$ compressed at both ends to $I-L$ joins only opposite spectral signs of $H$. On same-sign high energies its scalar divided difference vanishes, including repeated eigenvalues. Hence the term with five high projections has trace zero by odd alternation of those signs. All remaining terms have at least one projection of rank at most $12|B|$. Bound that trace by its rank times the five operator norms. In each nonzero component there is one mass derivative, of norm at most $C/\delta$, and four twist derivatives of norm at most $Ch/(N\delta)$. The absolute integral of the five-form, including the fixed Chern prefactor and torus angular volume, is thus at most

$$
               C\frac{|B|}{V}\frac{h^4}{\delta^5}=o(1).
 \tag{2}
$$

Indeed $|B|/V\le C\beta^{-50}$, $h\le C\beta$, and $\delta^{-1}\le\sqrt\beta$ eventually. The mass interval has length at most one. Since the fixed transition matrices have no twist or mass derivatives, the angular faces cancel under Stokes' theorem. Equations (1)–(2) compare the two endpoint integrals of the smooth four-form even at fields with exact eigenvalue crossings at intermediate masses.

**Reference and endpoint.** At $u=-1$ replace $f$ by a fixed smooth step $f_0$ with transition inside $(-1/8,1/8)$. The difference of their values has rank at most $12|B|$, and each differentiated difference has rank at most $24|B|$ because its high-to-high compression vanishes by the divided-difference formula at this fixed larger cutoff. Telescoping $F(dF)^4$ therefore costs at most $C(|B|/V)(h/\delta)^4=o(1)$.

To compute this fixed-width reference integral, first remove the changes in its *derivative weights* from the adapted site frame. The replacement of $W_\mu$ by the conjugate of the originally distributed derivative at that same twist changes only rows and columns in a one-step enlargement of the $2R$ collars, of total site fraction at most $CR^4\beta^{-50}$. The operator norm of the difference is at most $Ch$ and its normalized Hilbert–Schmidt norm (ordinary Hilbert–Schmidt norm divided by $\sqrt V$) is at most $Ch(R^4\beta^{-50})^{1/2}$. The fixed Fourier derivative $df_{0,H}$ is bounded on this norm, by the same Duhamel formula with unitary factors. Telescoping the four derivative factors and using the other three operator norms at most $Ch$ gives a normalized trace error $C h^4 R^2\beta^{-25}=o(1)$. The resulting five factors are exactly the conjugates of the corresponding uniformly distributed-frame factors; cyclicity cancels the site conjugation. All the remaining derivative norms are bounded independently of the cutoff. Finite hopping-polynomial approximation at this *fixed* transition width and the averaged plaquette fillings, with $E/V\to0$, now identify the limit with the free reference trace as in [the twist Chern calculation](critical_mass_twist_chern_crossing.md). At free mass $-1$ the spectral gap is at least one and $f_0$ agrees with the negative projector on its spectrum. Its integrated Chern character has absolute value three.

If any twist at $u=-\delta$ has least singular value at most $1/N$, this endpoint supplies the asserted physical singular resolution directly. Otherwise, on the whole twist torus the actual negative projector $P$ at $-\delta$ has $\|N\partial_\mu P\|\le C h/\delta+O(N^{-9})$: on the two opposite signs above the low cutoff use the Sylvester inverse bound $8/\delta$ whenever an end is high and use the bound $N/2$ times $\|W_\mu L\|$ when both ends are low. The ranks of $P-F$ and its differentiated difference are at most $12|B|$ and $24|B|$, respectively. The same telescoping argument bounds the error in replacing the smooth endpoint trace by the true negative Chern character by $C(|B|/V)(1+h/\delta)^4=o(1)$. Integrality then forces its absolute value to be three. The homotopy to positive mass has trivial endpoint bundle, so some intermediate real mass has an actual zero at a twist. Changing to any target twist costs at most $4\pi/N$. The [uniform valence half-plane estimate](critical_mass_signed_half_plane.md) excludes $w\ge-b_{\rm val}/\beta$ on one further event of exceptional signed total variation $Ce^{-c\beta^2}$. In the first alternative $w=-\delta$ already lies strictly below this boundary.

A mass mesh of spacing at most $1/N$ contains at most $2+N\delta$ points on the resulting interval. Choosing its largest-event point in the positive all-antiperiodic lift costs the reciprocal of this number and adds at most $1/N$ to the singular-value bound. The norm estimate at every target twist uses the same valence mass, and the original sixteen signed sea seams differ from the positive comparator by $o(1/N)$ on all events. This proves the stated deterministic-mass bound. The mesh selection holds the real sea fixed and supplies no Ward overlap at the selected valence mass.
