# Odd periods in the signed action distribution

Use the same fundamental Wilson half-traces, oriented cofactor and independent histories as in the [action-shell calculation](ward_action_shells.md). Write $S$ for the sum of all half-traces in the histories under consideration. Stripping the constant Wilson exponential leaves the tilt $e^{\beta S}$. Fix an odd period $N$ divisible by three, $N\ge39$, and $V=N^4$.

## First odd coefficient

At fixed adjoint links, average over the independent center signs of every fundamental link. In a row with two separated clover leaves $A,B$, both face signs occur once. A term with $j$ extra action faces survives only if the faces of odd total multiplicity form a closed binary two-chain (its boundary contains each edge an even number of times). An elementary three-cube has six faces, so total area modulo two is unchanged under addition of a boundary. For odd $j$ the resulting class in the second homology of the torus is nonzero. Indeed the zero class is a sum of cube boundaries.

Some coordinate two-plane projection of that class is nonzero, since the six coordinate two-tori generate the second homology over the binary field. The projected cycle then contains all $N^2$ plaquettes of that two-torus: an edge shared by successive squares forces equal coefficients. Thus at least $N^2$ original faces occur. At equality all faces are parallel to the same coordinate plane and closure forces a single flat coordinate two-torus. This proves that odd one-history coefficients below $N^2-2$ vanish. At order $N^2-2$ the only surviving action faces are the whole plane containing $A,B$ with those two marked faces removed. Its coefficient in the exponential, conditional on the lifts, is
$$
 \prod_{p\in\Pi\setminus\{A,B\}} q_p
$$
if such a plane $\Pi$ exists, and zero otherwise. All the action faces are distinct, so the factorial cancels. This factor multiplies the two original leaf rows and their full cofactor. Since the physical clocks are separated, the plane must contain the time direction. Both leaves are electric.

The other history needs at least two action faces, by the separated-boundary argument. Consequently every odd Haar moment of the **two-history** Ward numerator in $S$ below order $N^2$ vanishes. The first possible odd coefficient is particularly sparse. Use the original two-trace columns $\tau$ and $s$ of the mixing and supersymmetry current differences. A superscript in brackets denotes the Taylor order of a Haar-integrated column with the stripped Wilson weight. The original clover identity $S_0+T_0=\gamma_0\chi^B$ contains only the magnetic sink in this sum. Hence $s^{[N^2-2]}=-\tau^{[N^2-2]}$ and the coefficient of order $N^2$ in the stripped numerator is exactly
$$
 \det\big(\tau^{[N^2-2]},s^{[2]}+\tau^{[2]}\big).
$$
The second column uses the order-two dressed leaves $q_A q_B$ in the independent history. No sign of this coefficient is assumed. [Center projection and dressed leaves][haar] · [Physical magnetic column](fixed_coupling_sign.md)

## A gap at the negative end

For one history let $D=\sum_{p\ {\rm plaquettes}}(1+q_p)$ be the sum of deficits from the opposite center. Uniformly in the odd period,
$$
 \frac43\ \le\ \min_U D(U)\
 \le 6N^4\big[1-\cos(\pi/N^2)\big]\ <\ 3\pi^2.                      \tag{1}
$$
At a vertex take the four based cycle holonomies in the coordinate directions, written as unit quaternions with imaginary parts $v_i$ for cycle labels $i=1,2,3,4$. The squared chord distance of the $i,j$ commutator from $-1$ is $4(1-|v_i\times v_j|^2)$, by multiplying quaternions. For the positive three-dimensional matrix $M=\sum_{i\ {\rm cycles}} v_i v_i^T$ we have
$$
 \sum_{\substack{i<j\\{\rm cycle\ pairs}}}|v_i\times v_j|^2
 =\frac{(\operatorname{tr}M)^2-\operatorname{tr}(M^2)}2
 \le\frac{(\operatorname{tr}M)^2}{3}\le\frac{16}{3}.
$$
The six squared chord distances therefore sum to at least $8/3$. Unroll the $i,j$ coordinate torus at the vertex to an $N$ by $N$ square. Its boundary holonomy is that commutator up to inversion. Successive removal of squares writes it as an ordered product of conjugated plaquettes. Each removal cancels an internal edge against its reverse, with a based transport conjugating the added square. The product of their $N^2$ central replacements $-1$ is $-1$. The triangle inequality and Cauchy–Schwarz bound the squared distance by $2N^2$ times the sum of $1+q_p$ over that plane, since $|U_p+1|^2=2(1+q_p)$. Average over every base vertex. Each plaquette belongs to $N^2$ based planes of its own orientation and the average divides by $N^4$. Thus $8/3\le2D$.

For the upper bound use a common diagonal circle in $SU(2)$ and angle $\theta=\pi(1-N^{-2})$. In one coordinate plane $i<j$, give the $j$ link angle $\theta x_i$ and on the $i$ wrap seam give the $i$ link angle $-\theta N x_j$, with site coordinates $0,\ldots,N-1$. The plaquette angle is $\theta$ modulo $2\pi$ also at the double seam since $\theta N^2$ is an integer multiple of $2\pi$. Multiply the six commuting link fields. Every face has half-trace $-\cos(\pi/N^2)$, proving (1). The first inequality need not be sharp.

## Odd reflection of the original numerator

Write $w(s)$ for the signed Haar numerator density at two-history $S=s$. It is the density in total Wilson action reflected about $12V$. Equation (1) implies $w(-s)=0$ for $12V-8/3<s<12V$. At $N=39,45$ and $m=-1/2592$ the [action density at the positive end](ward_action_shells.md) is strictly negative. In particular $w(s)-w(-s)$ is nonzero. For every odd $j=1,3,\ldots,N^2-2$,
$$
 \int_0^{12V}s^j\,[w(s)-w(-s)]\,ds=0 .
$$
Under $x=s^2$ these equalities annihilate the polynomials of degrees $0$ through $(N^2-3)/2$ against the pushforward of $s[w(s)-w(-s)]\,ds$. If there were fewer than $(N^2-1)/2$ sign changes, multiply linear factors at the changes and choose one overall sign. This gives a polynomial of allowed degree with strictly positive integral, a contradiction. There are consequently at least **760** and **1012** alternations at periods 39 and 45 respectively. The density is taken on its open intervals of regularity; null sets do not count as sign changes. These are signs of a reflected **difference**. For physical stiffness the full numerator also involves the independent even part of the same density. Neither the number of changes nor the vanishing odd moments evaluates that integral.

[haar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/strong_stiffness_ward_haar.md
