# A fractional Pfaffian moment uniform in the exterior links

On an even thermal Wilson lattice, fix every link outside a patch of $r$ bonds. Let $P$ be the charge-normalized bare adjoint Majorana Pfaffian at a fixed real mass. Let $M$ be the maximum of $|P|$ on the patch and assume $M>0$. For product probability Haar on its free links and $0<s<1/4$,
$$
\int (M/|P|)^s\,dU
\le
\left[\frac{\Gamma(1/2-2s)}{\sqrt\pi\,\Gamma(2-2s)}\right]^r .
\tag{1}
$$
The coefficient per link is independent of the mass, the exterior links, and both lattice extents. In particular the Haar probability of $|P|\le uM$ is bounded by the right side times $u^s$ for $0<u<1$.

**One link.** Left-translate a maximizing tuple to identity. On an adjoint rotation of angle $t$ about any fixed axis, each coefficient of $e^{it}$ or $e^{-it}$ in the full Wilson matrix has rank at most four, two for the forward spin projection and two for the reverse projection. Thus the determinant has Laurent exponents in $[-4,4]$. The Pfaffian is a Laurent polynomial whose square is the determinant. Its exponents lie in $[-2,2]$. Clearing the two negative powers gives an ordinary polynomial of degree $d\le4$.

In unit-quaternion Haar coordinates the rotation axis is uniform and the adjoint angle has density $(1-\cos t)/(2\pi)$ on $[0,2\pi]$. For any complex root $a e^{i\phi}$ with $a\ge0$,
$$
|e^{it}-a e^{i\phi}|^2
=(1+a)^2\sin^2((t-\phi)/2)+(1-a)^2\cos^2((t-\phi)/2).
$$
The root factor at the anchor is at most $1+a$. Apply Hölder with exponent $d$ to the $d$ inverse root factors. At $b=ds<1$, let $J_b=\Gamma((1-b)/2)/(\sqrt\pi\,\Gamma(1-b/2))$, the circle average of $|\sin(t/2)|^{-b}$. The odd Fourier coefficient vanishes by symmetry, and the first cosine coefficient is $J_b-2J_{b-2}=bJ_b/(2-b)$. Consequently
$$
\int_0^{2\pi}\frac{1-\cos t}{|\sin((t-\phi)/2)|^b}\frac{dt}{2\pi}
=J_b\left(1-\frac{b\cos\phi}{2-b}\right)
\le\frac{2J_b}{2-b}.
$$
The maximum increases with $b$, so taking $b=4s$ yields the factor in (1). Constant slices satisfy the same bound. Integrate one link at a time with its value at the anchor on the right. A zero conditional anchor gives the extended upper bound $+\infty$ in that step. Tonelli's theorem finishes at the nonzero full anchor $M$. The general rotation polynomial $[(1+\operatorname{tr}U_{\mathrm{adj}})/4]^2=\cos^4(t/2)$ attains the one-link constant. Its inverse moment diverges at $s=1/4$. The precise critical exponent for a physical Pfaffian requires additional information.

**Ward moments.** On the full torus $M>0$ at every real base mass, since each free antiperiodic temporal momentum has nonzero sine on an even time circle. For a signed endpoint or base numerator $F$, either the Pfaffian or one of its 18 marked cofactors, the absolute-base $(1+s)$ moment has numerator
$$
\int e^{-\beta S_W}|F|^{1+s}|P|^{-s}\,dU < \infty
$$
by compactness and (1). Here $S_W$ is the sum of the fundamental plaquette prices. A finite compatible October gauge conditioning has bounded likelihood and positive normalization, so the conclusion persists at each prescribed output. At either certified center mass the [regular projected zero](README.md) gives infinite second moment for the marks. Thus the proven interval of finiteness now includes every exponent strictly below $5/4$. For fixed $r$ the Haar bound (1) is uniform. For the full lattice its right side grows exponentially in the number of free links.

# Conditional refresh of a physical Ward patch

Let $W$ be the [three-mass positive cofactor envelope](../../bounded_ward.md) and let $w=e^{-\beta S_W}$ at $\beta\ge0$. On any patch with nonzero conditional normalization the density of $wW$ with respect to patch Haar, after normalizing, is at most
$$
\left[\frac{\pi\,928200\,e^{3/2}}{8}(6+8\beta)^{3/2}\right]^r .
\tag{2}
$$
Independently proposing its $r$ Haar links and making the usual Metropolis decision therefore minorizes the normalized conditional target by the reciprocal of (2). This bound holds on the specified patch with the rest of the field frozen. At logarithmically growing Wilson stiffness it loses only a power of the logarithm for fixed $r$.

For a single fundamental quaternion link rotate $U$ to $Uq$, with $q=(\cos\theta,n\sin\theta)$ and unit axis $n$. The staple has Euclidean norm at most six. For at least half the axes the coefficient of $\sin\theta$ in the log density change is nonnegative. On these axes, with $A=6\beta$,
$$
w(Uq)/w(U)\ge \exp[-A(1-\cos\theta)],\qquad 0\le\theta\le\pi .
$$
Each signed body or marked entry $F$ has fundamental angular degree at most six. The complementary Pfaffian contributes at most four and each of the two clovers contributes at most one. Therefore $R(x)=(1+x^2)^6F(Uq)$ has degree at most twelve in $x=\tan(\theta/2)$.

On $[0,h]$ apply the shifted Legendre expansion to $x^2R(x)$, of degree at most fourteen. Its second derivative at zero is $2R(0)$. The degree-$j$ Legendre polynomial $P_j$ has $\max_{[-1,1]}|P_j|=1$ and $|P_j''(-1)|=(j-1)j(j+1)(j+2)/8$ for $j\ge2$. The shifted squared norm is $h/(2j+1)$. Hence
$$
|R(0)|\le\frac{928200}{h^3}\int_0^h x^2|R(x)|\,dx,\qquad
928200=\frac14\sum_{\substack{2\le j\le14\\\mathrm{Legendre\ degrees}}}(2j+1)(j-1)j(j+1)(j+2).
$$
The radial Haar density is $16x^2/[\pi(1+x^2)^3]$. Integrating on the favorable half of the axes gives
$$
w(U)|F(U)|\le\frac{\pi\,928200}{8h^3}
\exp[(9+2A)h^2]\int w|F|\,dU.
$$
Take $h^2=3/[2(9+2A)]$. For each mass select a component attaining its maximum at the original link. Sum the three resulting inequalities and bound the integrand by $wW$. Iterating this pointwise inequality over the patch proves (2).

For gauge-invariant marks both (1) and (2) allow a smaller exponent. In the patch graph fix all vertices incident to an exterior bond. If $i$ vertices remain, and $c$ connected components have no fixed vertex, select one root in each such component. A forest to these roots and the previously fixed vertices gauges $i-c$ links to the identity, with unit Haar Jacobian. The exponent becomes $r-i+c$. On the connected full four-torus with $V$ sites this is $3V+1$. Under further conditioning by an October likelihood with known positive lower and upper bounds, the minorization coefficient acquires their ratio. A global mixing rate for a succession of small-patch updates needs an additional comparison.

[Independent Codex review and sharp one-link argument](haar_pfaffian_inverse_moment_review.md)
