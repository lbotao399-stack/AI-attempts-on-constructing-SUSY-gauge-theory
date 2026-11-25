# A bounded comparison at every prescribed physical terminal Wilson field

Use the two distinguished intercell links and the two positive conditional Haar densities $p,p'$ at a fully prescribed terminal tuple from the [prescribed-terminal comparison](critical_mass_prescribed_terminal_noise_courses.md). The terminal stiffnesses $t/\beta,t'/\beta$ have distinct finite positive limits. Their penultimate stiffnesses are at most $C\beta$. There is a constant $c>0$, uniform in both private-link predictions, every conditioned field and the cutoff, such that eventually
$$
                    \frac12\int |p-p'|\,dH\ge c .                    \tag{1}
$$
Here $H$ is product Haar probability on two unit quaternions. Accordingly the exact readout acting by one and zero on the two courses has a cutoff-independent supremum norm, with all terminal gauge links prescribed and the true terminal gluino pin present. As in the cited proof its extra source multipliers can use every link except the two private integration variables.

**Variation on the posterior scale.** Write $a=|B+(u+v)/27|$, where $u,v$ are the two private unit quaternions and $B$ is fixed in the conditioning. In the product round metric on the unit three-spheres set
$$
                 r^2=\big(\sqrt{a^2+\beta^{-2}}+\beta^{-1}\big)/\beta .
$$
Then $r^2$ is comparable to $(a+\beta^{-1})/\beta$ by absolute constants, $\beta^{-1}\le r\le C\beta^{-1/2}$, and $|\nabla r|\le C$. At either stiffness the log density is a constant plus two linear functions on the spheres with coefficients bounded by $C\beta$, minus $\log Z(ta)$, where $Z(k)$ is the Haar integral of the exponential of $k$ times one real quaternion coordinate. Write $L(k)=(\log Z)'(k)$. Exponential tilting gives $L(0)=0$, $0<L'(k)\le1$, and $L(k)\le1$. The [Haar radial integral](critical_mass_october_noise_courses.md) gives $L'(k)\le C/(1+k)^2$. Indeed the variance of the real coordinate is bounded by the second moment of its defect from one, whose numerator for $k\ge1$ is bounded by $Ck^{-7/2}$ and denominator bounded below by $ck^{-3/2}$ after removing $e^k$.

The Euclidean radial Hessian of $\log Z(t|A|)$ has radial and tangential eigenvalues $t^2L'(ta)$ and $tL(ta)/a$. Both are at most $C\beta/(a+\beta^{-1})$, including the limit at zero by smoothness. Restriction to the two spheres adds second derivatives of $A=B+(u+v)/27$ times a Euclidean gradient of norm at most $t$. The linear terms contribute at most $C\beta$. Thus $r^2\|\nabla^2\log p\|\le C$ uniformly, and the same holds for $p'$.

For $I=\int r^2 |\nabla\log p|^2 p\,dH$, integration of the divergence of $r^2p\nabla\log p$ on the compact product gives
$$
 I=-\int p\,r^2\Delta\log p\,dH-2\int p\,r\langle\nabla r,\nabla\log p\rangle\,dH
   \le C+C\sqrt I.
$$
This yields a uniform bound on $I$ and its counterpart under $p'$. Choose $K$ so each probability of its own event $r|\nabla\log p|>K$ or $r|\nabla\log p'|>K$ is at most $1/8$. If the distance in (1) exceeds $1/4$ the desired result already holds. Otherwise the set where both gradients satisfy these bounds has $p$-probability at least $1/2$.

**Uniform mixed difference.** Fix such a point $x=(u,v)$. On a ball of radius $c_0r(x)$ the scales $r(y)$ and $r(x)$ are comparable since $r$ is uniformly Lipschitz. Take $c_0$ small enough also on twice this ball. Integrating the Hessian bounds on geodesics gives gradient norms of both log densities at most $C_K/r(x)$ there. In particular $p(y)/p(x)$ lies between two fixed positive constants.

Interchange the course labels in the following difference if necessary so $t>t'$. For $h(a)=\log Z(ta)-\log Z(t'a)$, monotonicity of $L$ and $L(k)\ge c\min(k,1)$ give
$$
  h'(a)/a\ge (t-t')L(t'a)/a\ge c\beta/(a+\beta^{-1}).
$$
The lower bound for $L$ follows from the continuity and strict positivity of its variance derivative on $[0,1]$ and monotonicity afterward. Choose a unit ambient vector $e$ orthogonal to $B,u,v$ and perturb to $u\cos\delta\pm e\sin\delta$, $v\cos\delta\pm e\sin\delta$, with $\delta=c_0r(x)/10$. All four corners are in the stated ball. Their two distinct squared radii differ by $4\sin^2\delta/27^2$ by the [two-link identity](critical_mass_prescribed_terminal_noise_courses.md). Each radius $a_*$ satisfies $a_*+\beta^{-1}\le C(a(x)+\beta^{-1})$ by the triangle inequality and $r(x)\le C(a(x)+\beta^{-1})$. The four-point mixed difference of $\ell=\log(p/p')$ cancels both one-link terms and the normalizers. Its modulus is at least
$$
                c\,\beta\sin^2\delta/(a(x)+\beta^{-1})\ge c_1>0 .
$$
This integrates $h'(a)/a$ in the squared radius; the constants include the fixed factor $27^{-2}$. One corner has $|\ell|\ge c_1/4$. By the local gradient bound, some ball of radius $c_2r(x)$ around that corner lies in $|\ell|\ge c_1/8$ and within the ball about $x$.

Let $E$ be this latter log-ratio level set. Six-dimensional round product balls of the radii in use have Haar volume between fixed multiples of the sixth power of the radius. Hence at every common typical point $x$,
$$
 r(x)^{-6}\int_{E\cap B(x,c_0r(x))}p(y)\,dH(y)\ge c p(x).
$$
Integrate in $x$ and use Fubini. For fixed $y$ all centers on the left obey $r(x)$ comparable to $r(y)$ and lie within $C r(y)$ of $y$. The integral of $r(x)^{-6}$ over those centers is thus bounded uniformly. The common typical set has probability at least $1/2$, so $\int_E p\,dH\ge c'$. On $E$, $|1-p'/p|\ge1-e^{-c_1/8}$. This proves (1).

**Full terminal coefficients.** Let $D=\{p\ge p'\}$ in the two-link fiber. Its two conditional probabilities differ by the left side of (1). The readout
$$
 \frac{\mathbf1_D-\int_D p'\,dH}{\int_D(p-p')\,dH}
$$
is measurable, gauge invariant and has modulus at most $1/c$. Its conditional expectations are exactly one and zero. All other prescribed-link kernels and the full terminal Majorana polynomial are independent of the two private links given the exterior. Thus on the first course insertion recovers each undivided coefficient, and on the second it gives zero. These are statements for each prescribed field and each bare mass. Normalization by its physical scalar is available at fields and masses where that scalar is nonzero. The readout uses the two penultimate links as well as the prescribed data.
