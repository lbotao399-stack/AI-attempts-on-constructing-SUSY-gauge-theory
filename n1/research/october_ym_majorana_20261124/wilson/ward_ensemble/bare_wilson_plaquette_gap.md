# A curvature bound for the bare Wilson fermion on the original gauge ensemble

Use the unblocked four-dimensional Wilson action, the adjoint Wilson operator $D_W(m)$ with Wilson parameter one and the charge-normalized thermal Majorana orientation of the [Ward measurement](README.md). Denote the number of fine sites per direction by $N$ and the Wilson inverse coupling by $\beta$. The real part of an operator denotes its Hermitian part. In the probability below multiply the original Wilson density by the absolute bare Pfaffian or by the comass of any nonzero alternating tensor of bare complementary Pfaffians at the chosen mass. The latter is the supremum of the coefficient on orthonormal source frames, as in the [joint-source convention](../averaged_gap/logarithmic_joint_sources.md), here using only the original fine slots.

For each fixed $K>0$ take $\beta=4\log N/K$. There are constants $c_*,c,C>0$ such that, on every sufficiently large fine torus, the event
$$
\operatorname{Re} D_W(0)\ \ge\ \frac{c_*}{1+\beta} I
$$
has probability at least $1-CN^4\exp(-c\beta^2)$. The event is independent of the test mass and the probability bound is uniform in the mass and source order of the positive law wherever that law is defined. Consequently for $m\ge-c_*/[2(1+\beta)]$ the oriented bare Pfaffian is positive on this event, and the event bounds the inverse norm by $2(1+\beta)/c_*$. The constants here provide no certified inclusion of the physical critical mass.

## A single conditional gauge link

Fix all other links. A selected fundamental link, or a based plaquette holonomy containing that link exactly once, is a unit quaternion $q$. The plaquette change of variables uses left and right translations and possibly inversion, which are orthogonal real maps. Six Wilson plaquettes depend on the link. After a constant is removed their weight is $\exp(B q\cdot q_*)$, with a unit center $q_*$, $0\le B\le6\beta$, and Euclidean scalar product in four real dimensions. This follows from linearity of the real part of quaternion multiplication in each factor. At $B=0$ any center suffices. The additional weight has the form $\|P(q)\|$ with $P$ a tensor-valued quaternion polynomial of degree at most 24. Indeed each varying entry in $CD_W$ uses one of the twelve spin-color coordinates at each link endpoint. At most twelve such entries can occur in one matching and each has adjoint degree two. Deleting any source slots preserves this bound.

Here is a uniform conditional estimate. Put $r=(1+B)^{-1/2}$ and let $t$ be spherical distance to $q_*$. With respect to probability Haar measure the normalized density satisfies
$$
\frac{e^{B q\cdot q_*}\|P(q)\|}{\int e^{B q'\cdot q_*}\|P(q')\|\,dq'}
 \le C r^{-3} e^{-c t^2/r^2}.                                      \tag{1}
$$
Only the polynomial degree enters the constants. To prove it let $M_r$ be the maximum of $\|P\|$ on the closed radius-$r$ ball about $q_*$. On each great circle a restriction multiplied by $e^{idt}$ is a polynomial in $e^{it}$ of degree at most $2d$ for $d=24$. Interpolating on $2d+1$ equally spaced nodes in $[0,r]$ on a great circle from $q_*$ gives $\|P(q)\|\le C(1+t/r)^{2d} M_r$. This uses numerator chords at most $t+r$ and denominator chords bounded below by a degree-dependent multiple of $r$.

At a maximizer of $M_r$ use polar coordinates about that maximizer. On each ray take one node in each of $2d+1$ separated subintervals of $[r/2,r]$, each of length $r/[4(2d+1)]$, with norm at most its interval average. At the origin of the ray all numerator chords are at most $r$ and all denominator chords are at least a degree-dependent multiple of $r$. The interpolation bound gives $M_r\le C r^{-1}\int_{r/2}^r\|P\|\,dt$ on each ray. Integrate over directions with the Haar radial factor $2\sin^2(t)/\pi$. This gives an integral at least $c r^3 M_r$ on the ball of radius $2r$ about $q_*$. There the Wilson weight is at least $e^{B-2}$. In the numerator use $1-\cos t\ge 2t^2/\pi^2$ and absorb the polynomial factor in the Gaussian for $B\ge1$. For $B<1$, $t/r\le\pi\sqrt2$ and all factors are bounded. This proves (1), including vector-valued coefficients. Exteriors with zero normalization have zero marginal.

For any fixed two-plane in quaternion coordinates, let $z$ be the orthogonal projection of $q$ onto that plane. Haar has uniform disk measure for $z$ and uniform independent angle on the remaining circle of radius $\sqrt{1-|z|^2}$. If $|z|\le1/2$, the circle radius is at least $\sqrt3/2$. The integral in its angle of $e^{-c t^2/r^2}$ is at most $Cr$ uniformly in the center. Indeed spherical distance dominates chord distance. If the center's projection onto the complementary plane has length below $1/4$, the squared chord is bounded below by $(\sqrt3/2-1/4)^2$. Otherwise that squared chord dominates $c(1-\cos\theta)$ after rotating the angle. Integrating this bound in (1) gives for every $h>0$
$$
\mathbb P(|z|\le h\mid\text{other links})\le C(1+\beta)h^2 .      \tag{2}
$$
For $h>1/2$ enlarge $C$. The angle, the center and the two-plane can depend on the fixed exterior.

## Two plaquettes and a box estimate

At a site take the two forward plaquettes in planes $01,23$ and write $s_x$ for the least singular value of their stacked adjoint differences from the identity. With imaginary quaternion vectors $v,w$ in the two holonomies, on $|v|\ge|w|$ the stacked Gram matrix dominates
$$
4|w|^2(2I-n_1n_1^T-n_2n_2^T),\qquad n_1=v/|v|,\quad n_2=w/|w|.
$$
Its least eigenvalue is at least $2|w-(w\cdot n_1)n_1|^2$, since $2(1-|n_1\cdot n_2|)\ge1-(n_1\cdot n_2)^2$. The zero-vector cases have Haar measure zero. Apply (2) to one private link of the second plaquette, with the first plaquette fixed. Exchange the two plaquettes for the other ordering. Even conditioning on every link except the two private links, the tower property gives
$$
\mathbb P(s_x\le h\mid\text{exterior of the two links})\le C(1+\beta)h^2.  \tag{3}
$$
The proof does not factor the two-link conditional density.

Choose $h=\eta/\sqrt{1+\beta}$ with fixed $\eta>0$ small enough to put the right side of (3) below $1/64$. In each rectangle with fine side lengths between $L$ and $2L$ take the lower corners of disjoint two-site cubes in every direction, discarding the last layer when needed. For $L\ge4$ their number $M$ is at least the volume of the rectangle divided by 81, since $\lfloor n/2\rfloor\ge n/3$. Each tested pair leaves all other tests fixed when its private links vary. Conditioning successively bounds the probability that any specified $j$ tests fail by $64^{-j}$. A union bound gives probability at most $2^M 64^{-M/2}=4^{-M}$ that at least half the tests fail.

On a rectangle with at least half the tests good, write $W$ for half the squared covariant fine gradient summed over its internal bonds. Each of the two loops telescopes with squared loss at most four times its edge energies. All tested loops are edge-disjoint, including within each pair. The thermal signs cancel on these contractible loops. Thus a spinor $x$ satisfies
$$
 h^2\|x_{\rm good\ corners}\|^2\le8W .
$$
The good corners have density at least $1/162$. For the scalar site norms $f$, their average $\bar f$, and rectangle volume $V$, this gives
$$
 V\bar f^2\le324(\|f_{\rm good\ corners}\|^2+\|f-\bar f\|^2),
 \qquad \|f-\bar f\|^2\le 2 L^2 W.
$$
The second inequality uses the rectangular Neumann gap at least $4/(2L)^2$ and the diamagnetic inequality on each bond. Hence
$$
 \|x\|^2\le(2592 h^{-2}+650 L^2)W .                               \tag{4}
$$
Take $L=\lfloor\sqrt{1+\beta}\rfloor$, partition each coordinate circle into intervals with lengths in $[L,2L]$, and union bound over at most $N^4$ rectangles. Their defect probability is at most $N^4 4^{-L^4/81}$. On their common good event add (4) and restore the nonnegative interrectangle bonds. The full $W$ equals $\operatorname{Re}\langle x,D_W(0)x\rangle$. This proves the assertion with $c_*=(2592\eta^{-2}+650)^{-1}$. On this event the real part stays strictly positive on the real mass ray from $m$ to large positive mass. The oriented sign thus agrees with its positive heavy-mass value.

## Physical source rows

Let $\varepsilon=N^4 4^{-L^4/81}$ and $m\ge -c_*/[2(1+\beta)]$. With $F_k$ the bare $2k$-row comass and $F_0$ the absolute bare body, (3) bounds the bad-event weight by $\varepsilon\int F_k$ for every $k$. On good fields the restriction of the charge-skew inverse to an orthonormal frame has norm at most $2(1+\beta)/c_*$. Taking its determinant square root in the Wick Pfaffian gives $F_k\le[2(1+\beta)/c_*]^k F_0$. The signed bare normalization is at least $(1-2\varepsilon)\int F_0$ with the common Wilson measure understood. Therefore the absolute integral of the original bare $2k$-row comass divided by the single signed partition is bounded by
$$
 \frac{[2(1+\beta)/c_*]^k}{(1-\varepsilon)(1-2\varepsilon)} .
$$
For two unit rows at fine graph distance $l$, an exponential distance weight of slope $a=\log[1+c_*/(32(1+\beta))]$ changes the Wilson operator by at most $8(e^a-1)$. The Neumann series on good fields gives the inverse bound $4(1+\beta)e^{-al}/c_*$. The bad fields contribute at most $\varepsilon\int F_1$. Thus the absolute two-row integral divided by the signed bare partition is at most
$$
\frac{1+\beta}{c_*(1-2\varepsilon)}
   \left[4 e^{-al}+\frac{2\varepsilon}{1-\varepsilon}\right] .
$$
Bounded gauge-dependent endpoint rows obey the same bound after multiplication by their pointwise norm bounds. At fixed positive separation as a fraction of the period, both terms beat every fixed inverse power of $N$. This applies before the two-projection Ward determinant and hence gives no lower bound on its denominator. The unblocked physical mass bracket remains open.

[Independent AI scope review](bare_wilson_plaquette_review.md)
