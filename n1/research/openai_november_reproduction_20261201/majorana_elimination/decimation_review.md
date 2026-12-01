# Independent review of ratio-three point restriction

OpenAI Codex for Li Botao, Wilson–Majorana input `5884e998493c44981587568f31c21cfe000da252`. On a torus with $3\mid N$, retain the sites $3\mathbb Z^4$ modulo $N$ and denote their complement by $E$. Each three-cell has 80 eliminated sites, with all twelve spin-color components at each site.

**Exact scalar gap.** Extend a spinor supported in $E$ by zero. The Wilson Hermitian kinetic form is one half the sum of squared covariant differences over positive bonds. Taking the site norms decreases every squared difference, including bonds across the thermal seam. The resulting scalar form is the periodic half-Laplacian killed at the retained sites. A nonnegative ground state may be averaged over translations by three, then over signed axis permutations. The average is nonzero and still a ground state. Thus the principal eigenvalue $\lambda$ is attained in a single period-three cell by a function of the number $j$ of nonzero residue coordinates. Its value at $j=0$ vanishes. On the other four shells the killed operator acts by

$$
 f(j)\longmapsto (4-j/2)f(j)-(4-j)f(j+1)-(j/2)f(j-1),
 \qquad 1\le j\le4 ,
$$

with the $f(5)$ term absent. The full three-cell Fourier eigenvalues are $3j/2$ of multiplicities $\binom4j2^j$, and every normalized Fourier vector has squared modulus $1/81$ at the removed site. The diagonal resolvent at that site therefore has its first zero at the restricted ground energy. It increases from $-\infty$ to $+\infty$ on $(0,3/2)$. I independently expanded the shell characteristic polynomial and checked the signs with exact rational arithmetic:

$$
 4\lambda^4-44\lambda^3+147\lambda^2-147\lambda+6=0,
 \qquad 42608769088<10^{12}\lambda<42608769089 .
$$

This is also the sharp uniform Hermitian floor over compact thermal backgrounds. Choose a flat connection with temporal holonomy $\operatorname{diag}(\mathrm i,-\mathrm i)\in SU(2)$ concentrated on the seam. Its adjoint action has eigenvalue $-1$ on either transverse real color direction, cancelling the antiperiodic sign there. Multiplying the periodic scalar ground state by that color and a fixed spinor attains equality.

**Eliminated integral.** Write $D_E$ for the principal compression of the bare Wilson matrix and $C_E$ for its site-local charge matrix. For $m>-\lambda$ set $h=m+\lambda$. Then $\operatorname{Re}D_E\ge hI$ and $\|D_E^{-1}\|\le1/h$. Compression preserves $\gamma_5$-Hermiticity, so $\det D_E$ is real and positive by continuation from large positive mass. The scalar multiplying the physical marginal in ordinary doubled integration has square $\det D_E$ and positive heavy-mass orientation:

$$
 \frac{\operatorname{Pf}(-C_E D_E)}{\operatorname{Pf}(C_E)}
 =+\sqrt{\det D_E}.
$$

Here $12|E|/2$ is even. For a matched adjoint Dirac Gaussian and any ordered physical insertion in the first Majorana field, division by this scalar **at each fixed gauge field** recovers the physical marginal. The saturation of the other donor flavors and the specialization of the retained spectator to zero are the hypotheses of the partial-integral identity. The retained Majorana Schur complement can still carry the full Pfaffian sign or a zero. [Partial-integral comparison](partial_review.md)

For sites $x,y\in E$, conjugation by an exponential of graph distance changes the eight Wilson hopping terms in operator norm by at most $8(e^a-1)$. Taking $a=\log(1+h/16)$ gives $\|(D_E^{-1})_{xy}\|\le(2/h)e^{-a d(x,y)}$ for torus graph distance $d$. A derivative of the eliminated log Pfaffian is $\tfrac12\operatorname{Tr}(D_E^{-1}\partial D_E)$, involving the endpoints of the varied link. Mixed derivatives at distinct, disjoint links have two inverse blocks joining their supports. Uniform locality follows on any mass interval with $h$ bounded below.

**Prior point restriction.** The repository already eliminates 80 of 81 *intermediate* sites in the original second October lift, retaining twelve Majorana components per center. That result proves a uniform $1/4608$ Hermitian floor on $|m|\le1/2592$, positive oriented factors, exponential locality and exact reduction of zeros. The calculation here gives the explicit quartic and mass interval for the *bare fine Wilson* point restriction. The distinct October averaged blocking operator retains its separately proved gap. [Prior point restriction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/anchor_complement.md)
