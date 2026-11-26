# A strict two-scale loss in the angular determinant

Independent mathematical review by OpenAI Codex for Li Botao. The input is the two-dimensional tangent-plane entropy determinant in the [correlated forest calculation](correlated_forest_mass.md). The [exact replay](check_dyadic_plaquettes.py) checks the noncommutative plaquette identity, the counting on periodic links and the rational gain.

### One pinching step

Take a periodic four-dimensional box with $v$ sites, two real coordinates per site, and orthogonal $2\times2$ edge transports. Write $A$ for the nearest-neighbor adjacency, with the transpose transport on the reversed edge. Its norm is at most eight. Initially let $a=8+\tau$, where $\tau>0$. The alternating site sign conjugates $A$ to $-A$. Consequently
$$
 \log\det(aI-A)=\tfrac12\log\det X,\qquad X=a^2I-A^2.
$$
Let $F$ retain the diagonal blocks of $X$ with respect to the 16 coordinate parities. The eight two-step backtracks at each site contribute $8I_2$. A path between distinct sites of the same coordinate parity uses two steps in the same direction. On each parity sublattice its block is therefore $(a^2-8)I-A_1$, where $A_1$ uses the length-two straight transports. The 16 sublattices together retain all $2v$ coordinates.

Write $E=X-F$. Both $X$ and $F$ are strictly positive and at most $a^2 I$. For $0\le t\le1$ put $Y=F+tE$. Differentiating twice gives
$$
 -\frac{d^2}{dt^2}\log\det Y
 =\|Y^{-1/2}E Y^{-1/2}\|_{\rm HS}^2
 \ge \frac{\|E\|_{\rm HS}^2}{a^4}.
$$
Here the Hilbert–Schmidt norm squared is the sum of squared matrix entries. The inequality follows by multiplying the middle matrix on both sides by $Y^{1/2}$. Since $F^{-1}$ is block diagonal, $\operatorname{tr}(F^{-1}E)=0$. Integrating the second derivative yields
$$
 \frac{\log\det(aI-A)}{2v}
 \le\frac{\log\det F}{4v}
       -\frac{\|X-F\|_{\rm HS}^2}{8v a^4}.                         \tag{1}
$$

For each of the six positive coordinate planes at each base site let $O_p$ denote the ordered plaquette holonomy and let $x_p=\|I_2+O_p\|_{\rm HS}$. The mixed two-step entry from its lower to upper corner is, up to sign, the sum of the two shortest transports around that plaquette. Multiplication by one transport's transpose gives its squared norm $x_p^2$. These entries are distinct for large periods. Thus $\|X-F\|_{\rm HS}^2\ge S_0$, where $S_0=\sum_{p\ {\rm plaquettes}}x_p^2$. Define $S_1$ on all 16 doubled-spacing sublattices in the same way. Their plaquettes are all $2\times2$ coordinate squares, with every original base site used once per plane. Applying (1) again after the initial factor $1/2$, the two normalized losses total at least
$$
 \frac{S_0}{8v a^4}+\frac{S_1}{16v (a^2-8)^4}.                  \tag{2}
$$

### Four plaquettes cannot all have the preferred sign at both scales

On one $2\times2$ square label its horizontal links left to right and bottom to top by $a,b,c,d,e,f$, independently of the scalar in (1). Label its vertical links from left to right on the lower row by $g,h,i$, and on the upper row by $j,k,l$. Denote the four positively oriented elementary plaquettes, indexed by the offsets of their lower-left vertices, by
$$
 p_{00}=ahc^{-1}g^{-1},\quad p_{10}=bid^{-1}h^{-1},\quad
 p_{01}=cke^{-1}j^{-1},\quad p_{11}=dlf^{-1}k^{-1}.
$$
The cancellations in the free group give the doubled boundary
$$
 (a p_{10}a^{-1})\,p_{00}\,
 ((gc)p_{11}(gc)^{-1})\,(g p_{01} g^{-1})
 =abilf^{-1}e^{-1}j^{-1}g^{-1}.
$$
For the resulting doubled holonomy $O_P$, telescope the product of the four conjugated elementary matrices against $(-I_2)^4=I_2$. Orthogonal left and right factors preserve the Hilbert–Schmidt norm, so
$$
 2\sqrt2=\|2I_2\|_{\rm HS}
 \le\|I_2+O_P\|_{\rm HS}+\|I_2-O_P\|_{\rm HS}
 \le x_P+\sum_{p\subset P\ {\rm elementary\ squares}}x_p .
$$
Cauchy–Schwarz gives $x_P^2+\sum_{p\subset P}x_p^2\ge8/5$. Summing over $6v$ doubled squares counts each elementary plaquette four times, hence
$$
        4S_0+S_1\ge48v/5.                                        \tag{3}
$$
For $a\ge8$, $a^2-8\ge7a$, so the first coefficient in (2) exceeds four times the second. Equations (2) and (3) give a uniform loss $3/[5(a^2-8)^4]$ in the entropy per site. This proof permits orientation-reversing transports.

### Depth and strict mass margin

For any fixed integer $h\ge2$, choose all periods divisible by $2^{h+1}$ and sufficiently large. At each later depth discard the nonnegative loss in (1). The final adjacency is traceless, since it has no loops from a site to itself. The arithmetic-geometric mean inequality bounds the normalized final log determinant by the log of its diagonal parameter. For $a_0=8+\tau$, $a_{k+1}=a_k^2-8$, this gives
$$
 \frac{\log\det((8+\tau)I-A)}{2v}
 \le 2^{-h}\log a_h-\frac{3}{5a_1^4}.                           \tag{4}
$$
For the actual tangent matrix on the high-amplitude set, the two singular values of an edge block $P_i^T R_{ij}P_j$ are $1,|n_i^TR_{ij}n_j|$. Choose its nearest orthogonal matrix by singular value decomposition. Its trace-norm error is $1-|n_i^TR_{ij}n_j|\le|n_i-R_{ij}n_j|^2/2$. The low-mode chord sum bounds the resulting full matrix trace-norm error by $O(v/\beta)$, with both orientations included. Extend the rectangle to a periodic box by padding each side to a multiple of $2^{h+1}$. Add zero adjacency on missing sites, then complete the orthogonal links there arbitrarily. The trace-norm change is $O(\alpha v+2^h v/B)$, where $\alpha$ is the missing site fraction and $B$ the shortest box side. This follows by summing the bounded trace norm of each added oriented edge at the missing or boundary sites. The added zero-adjacency vertices supply only their explicit scalar diagonal determinant. Along these comparisons both endpoint adjacencies have norm at most eight. The change of log determinant is bounded by the trace-norm error divided by $\tau$, by linear interpolation.

First choose finite $h$ and positive $\tau$, then take the shape tolerances sufficiently small and the cutoff sufficiently large. The chart dimension in the correlated trial remains the dimension of the actual high-amplitude set. Padding only enters the log determinant estimate. At $\tau=0$ in the resulting scalar constants, $a_0=8,a_1=56,a_2=3128$. The sequence $t_h=2^{-h}\log a_h$ decreases strictly, since
$$
 t_{h+1}-t_h=2^{-(h+1)}\log(1-8/a_h^2)<0 .
$$
It is bounded below by $\log4$, using $a_{h+1}\ge a_h^2/2$. Its infimum $t_\infty$ is approached by finite depths. Every strict negative value of
$$
  2\lambda u+t_\infty-\frac{3}{49172480}
      -3\log(1+4\lambda/3)
$$
is therefore available with a finite choice of $h$, then a sufficiently small fixed $\tau>0$. The gain $3/49172480=3/(5\cdot56^4)$ is strict relative to the dyadic infimum without (3). Maximizing over $\lambda>0$ gives every strict $u<2/x$, with $x>2$ the unique solution of
$$
 \log x-\frac{1}{3}\left(t_\infty-\frac{3}{49172480}\right)=1-\frac1x .
$$
The derivative of the left side minus the right side is $(x-1)/x^2>0$. At $x=2$ its sign is negative by $t_\infty\ge\log4$, and it tends to positive infinity. The source's forest probability and reconstructed-supercharge hypotheses carry over at every strict margin.

**Replay.** The script reduced the doubled boundary to eight letters with all bonds independent. On the $8^4$ torus it found $(S_0,S_1)=(98300,98492)$ for noncommuting signed permutation links, $(0,196608)$ with every elementary holonomy equal to $-I_2$, and $(147456,0)$ with every doubled holonomy equal to $-I_2$. Its integer incidence checks and rational coefficient comparisons passed.

### The exact extremum from a staggered comparison

The sharp loss in (1) uses all four oriented diagonals of each elementary plaquette. The two directions on a given diagonal transpose one another. The two paths on the opposite diagonal compare around a conjugate of the same plaquette, with a possible change of orientation. Each gives the same squared norm. With periods larger than four these account for all mixed displacements, so $\|X-F\|_{\rm HS}^2=4S_0$. The first pinching loses $S_0/(2va^4)$.

For coordinate $\mu$ and integer site $x$ multiply its positive link by the central sign $(-1)^{\sum_{\nu<\mu}x_\nu}$. This is periodic on all the even tori considered. Every elementary plaquette sign is reversed. The two consecutive signs on a straight length-two link multiply to one, leaving each child link unchanged. The squared distance of the transformed elementary holonomy from $I_2$ is therefore $x_p^2$.

Compare the child log determinant to that for unit child links. Write $a_1=a^2-8$. Since $a_1\ge56$, the trace-power series converges absolutely, uniformly after division by the number of sites. For an $n$-step closed child walk with holonomy $O_\gamma$, using orthogonality gives $2-\operatorname{tr}O_\gamma=\|I_2-O_\gamma\|_{\rm HS}^2/2$. Including the parent prefactor $1/2$ and the two tangent components, the excess over the unit-link child value is exactly
$$
 \frac1{8v}
 \sum_{n\ge1\ {\rm walk\ lengths}}\frac1{n a_1^n}
 \sum_{\gamma\ {\rm closed,\ rooted\ child\ walks\ of\ length}\ n}
       \|I_2-O_\gamma\|_{\rm HS}^2 .                               \tag{5}
$$
The sum is over all 16 child lattices. For each step sequence its possible starts comprise the $v$ original sites. A winding-free closed word on the covering lattice can be filled by at most $n^2/4$ child squares. First cancel adjacent inverse steps. Slide the first remaining step to its first inverse. Each exchange with a perpendicular step sweeps one plaquette and changes the holonomy by a conjugate of that plaquette or its inverse. Identical parallel steps exchange at no cost. Cancel the inverse pair and repeat. The cost is at most $(n-2)+(n-4)+\cdots\le n^2/4$. A four-step loop either cancels or bounds one square.

A filling with $f$ child squares lifts to $4f$ elementary plaquettes. Their conjugating paths preserve the Frobenius norm. Telescoping from the identity and then using Cauchy–Schwarz bounds the squared holonomy error by $4f$ times the sum of the $4f$ elementary errors squared, counting repeated plaquettes. Summing a fixed translated elementary face over every possible start costs at most $S_0$. Thus a fixed winding-free walk shape, summed over starts, costs at most $16f^2S_0$ in (5). There are at most $8^{n-1}$ such shapes because the first $n-1$ steps determine the final one. The two-step term vanishes. The four-step term costs at most $256S_0/(v a_1^4)$. For even $n\ge6$ the total cost is at most
$$
 \frac{S_0}{v}\sum_{n\ge6,\ n\ {\rm even}}\frac{n^3}{64}
       \left(\frac8{a_1}\right)^n
 \le\frac{S_0}{v}\frac{20}{19}\frac{216}{64}
       \left(\frac8{a_1}\right)^6 .
$$
Indeed consecutive summands have ratio at most $(8/6)^3/49<1/20$. Walks with nonzero winding have length at least the shortest child period. Their normalized total is bounded by the tail of $\sum_n(8/a_1)^n/n$, using $\|I_2-O_\gamma\|_{\rm HS}^2\le8$. This separate error tends to zero uniformly in the links as the shortest period grows, including backgrounds with zero local plaquette cost and nontrivial global holonomy.

At $a=8$ the excess coefficient in (5) has rational ceiling $1/38416+135/4470662$. The remaining loss is strictly positive:
$$
 \frac1{2\cdot8^4}-\frac1{38416}-\frac{135}{4470662}
 =\frac{1205699}{18311831552}>0 .
$$
It stays positive for $a>8$: each of $a^4/(a^2-8)^4$ and $a^4/(a^2-8)^6$ decreases there. For the explicit staggered field all elementary plaquettes are $-I_2$, all child links are the identity, and all mixed entries in the first pinching vanish. Hence this field attains the thermodynamic upper bound. With $k_\mu$ the four child momenta, the resulting entropy per parent site at $\tau\downarrow0$ is
$$
 \frac12\int_{[-\pi,\pi]^4}
 \log\!\left(56-2\sum_{\mu=1}^4\cos k_\mu\right)
 \frac{d^4k}{(2\pi)^4}.
$$
The integral is finite since its argument is at least 48. This is the unconditional optimum over orthogonal tangent-link fields. A restriction on the incoming fine curvature can decrease the attainable bound.

The exact replay enumerated 168 closed four-step shapes, including 48 shapes with one face and 120 with none. It enumerated 5120 closed six-step shapes. Its explicit fillings of lengths zero through five occur, respectively, $2192,1776,528,240,192,192$ times. For every shape it compared the signed boundary of all the swept faces with the original bond chain; the step-exchange construction supplies their requisite conjugations in the noncommutative holonomy. The last replay check verifies the displayed rational slack.
