# Two-scale loss in the correlated forest entropy

On a periodic four-dimensional rectangle of volume $v$, put an orthogonal $2\times2$ transport on each oriented bond, with the transpose on its reverse. Let $A$ be the corresponding nearest-neighbor adjacency. Fix a depth $h\ge2$. Take each period divisible by $2^{h+1}$ and greater than $4\cdot 2^h$, so that the distinct two-step displacements used below have distinct endpoints. Let $a=8+\tau$ with $\tau>0$, $a_0=a$, and $a_{i+1}=a_i^2-8$. For each level $i$, use the axial length-$2^i$ transports on all of its coordinate-parity sublattices. Let $S_i$ be the sum of $\|I+U_p\|_{\mathrm F}^2$ over one based, positively oriented plaquette $p$ per site and unordered coordinate plane on these sublattices. Here $U_p$ is its ordered holonomy and $\|\cdot\|_{\mathrm F}$ is the Frobenius norm. There are $6v$ such plaquettes at every level.

### The loss at one pinching

Alternating signs on the two site parities conjugates $A$ to $-A$. Since $\|A\|\le8$,
$$
\log\det(aI-A)=\tfrac12\log\det(a^2I-A^2).
$$
Write $D=a^2I-A^2$, and let $D_0$ be its block diagonal part for the sixteen coordinate parities. Each block of $D_0$ is $a_1I$ minus the axial two-step adjacency. The eight returning paths give $8I$. The remaining same-parity displacements are the two straight steps per axis. Each mixed displacement is one diagonal of a unique elementary square. The block there is minus the sum of its two shortest path transports. Its squared Frobenius norm equals $\|I+U_p\|_{\mathrm F}^2$ by orthogonal invariance. Re-rooting and reversing the face preserve this value. Counting both diagonals and both orientations gives
$$
 \|D-D_0\|_{\mathrm F}^2=4S_0.
$$
For $D_t=D_0+t(D-D_0)$, $0\le t\le1$, one has $0<D_t\le a^2I$. The first derivative of $-\log\det D_t$ vanishes at zero because $D_0^{-1}$ is block diagonal. The second derivative satisfies
$$
 \frac{d^2}{dt^2}[-\log\det D_t]
 =\|D_t^{-1/2}(D-D_0)D_t^{-1/2}\|_{\mathrm F}^2
 \ge a^{-4}\|D-D_0\|_{\mathrm F}^2 .
$$
Integration against $1-t$ gives $\log\det D_0-\log\det D\ge 2S_0/a^4$. Thus in $(2v)^{-1}\log\det(aI-A)$ the first loss is at least $S_0/(2va^4)$. Repeating on all parity blocks gives the next loss $S_1/(4va_1^4)$. Each further pinching has nonnegative loss. The remaining normalized log determinant is at most $2^{-h}\log a_h$, by concavity of the logarithm and zero trace of each adjacency.

### The relation between the two plaquette scales

In one coordinate plane denote the positive horizontal and vertical transports from site $(i,j)$ by $H_{ij}$ and $V_{ij}$, respectively. Multiply transports in traversal order. The unit face is
$$
 U_{ij}=H_{ij}V_{i+1,j}H_{i,j+1}^{-1}V_{ij}^{-1}.
$$
For $j=0,1$, the boundary of its horizontal two-face strip is $L_j=(H_{0j}U_{1j}H_{0j}^{-1})U_{0j}$. The boundary of the full $2\times2$ square is
$$
 U=L_0(V_{00}L_1V_{00}^{-1})
  =H_{00}H_{10}V_{20}V_{21}H_{12}^{-1}H_{02}^{-1}V_{01}^{-1}V_{00}^{-1}.
$$
This is the ordered product of four conjugated unit holonomies. Negating all four preserves their product because $-I$ is central. Write $X=\|I+U\|_{\mathrm F}$ and $x_p=\|I+U_p\|_{\mathrm F}$ for the four unit faces in this square. Telescoping the product of the four negated conjugates and using orthogonal invariance gives
$$
 \|I-U\|_{\mathrm F}\le\sum_{p\;\mathrm{unit\ faces\ in\ the\ square}}x_p,
 \qquad
 \|I-U\|_{\mathrm F}^2+X^2=8 .
$$
The second identity is the parallelogram identity and uses $\|I\|_{\mathrm F}^2=\|U\|_{\mathrm F}^2=2$. Each unit face occurs in four doubled squares when the anchors include all sixteen sublattices. Cauchy–Schwarz on the four unit faces gives
$$
 48v\le S_1+16S_0 .
$$
The triangle inequality alone gives $2\sqrt2\le X+\sum_p x_p$. Squaring with five terms proves the proposed $48v/5\le S_1+4S_0$. Its weighted version gives the entropy loss $12/(8a^4+a_1^4)$ by taking the squared norm over all anchors before applying weighted Cauchy–Schwarz. The parallelogram identity improves both estimates: since $a_1^4\ge8a^4$ for $a\ge8$,
$$
 \frac{S_0}{2va^4}+\frac{S_1}{4va_1^4}\ge\frac{12}{a_1^4},
 \qquad
 \frac{1}{2v}\log\det(aI-A)
 \le 2^{-h}\log a_h-\frac{12}{a_1^4}.
$$
In particular at $a\downarrow8$ the loss is $12/56^4$, which exceeds $3/(5\cdot56^4)$. Applying the same inequality to disjoint successive pairs of scales gives the stronger finite-depth subtraction
$$
 \sum_{\substack{0\le j<\lfloor h/2\rfloor\\\mathrm{pairs\ of\ dyadic\ scales}}}
 \frac{12}{4^j a_{2j+1}^4}.
$$

### The open forest rectangle

Use the high-amplitude core $S$ of size $s\ge(1-\alpha)v$ in the open Neumann rectangle of the [correlated trial][forest]. The volume $v$ here denotes the original rectangle before padding. For orthonormal tangent frames $P_i$, adjoint transport $R_{ij}$ and the selected unit color directions $n_i$, the tangent block $P_i^T R_{ij}P_j$ has singular values $1,|c_{ij}|$, where $c_{ij}=n_i\cdot R_{ij}n_j$. The two tangent planes have a common line, and their remaining principal-angle cosine has modulus $|c_{ij}|$. Choose an orthogonal polar factor on one orientation of every edge and its transpose on the reverse. Its trace-norm error on that edge is
$$
 1-|c_{ij}|\le1-c_{ij}=\tfrac12|n_i-R_{ij}n_j|^2.
$$
The correlated trial bounds the sum of squared chords by $2uv/[\beta(1-2\epsilon)^2]$ for a Neumann eigenvalue at most $u/\beta$. Doubling the one-edge trace-norm errors for the reverse blocks gives a total at most this sum.

Pad each side, originally between $B$ and $2B$, to the next multiple of $q=2^{h+1}$. For fixed $h$ the resulting volume $v'$ obeys $v'/v\le(1+q/B)^4$. Extend the core adjacency by zero on all missing sites, and complete the periodic torus by arbitrary orthogonal bonds. At most $8(v'-s)+4v'/B$ edges are added, counting possible seams between old sites. Each added symmetric edge matrix has trace norm four. All interpolating adjacencies have operator norm at most eight. Integrating the log determinant derivative along the straight interpolation therefore costs at most $1/\tau$ times the total trace-norm change. The zero extension adds exactly $2(v'-s)\log a$. The periodic normalized log determinant is at most $\log a$ by the zero trace, so its change of normalization from $v'$ to $s$ adds no positive term after subtracting this contribution. Consequently the normalized core entropy obeys the periodic bound above up to an upper error
$$
 \frac{C_{u,\epsilon}}{\tau}
 \left(\alpha+\frac{q}{B}+\frac{1}{\beta}\right)
$$
for $\alpha\le1/2$ and sufficiently large $B$ at fixed $h$.

For each fixed depth, first choose $\tau>0$ small enough to preserve the desired strict margin at $a=8$. Then choose the high-site deficit and geometric losses small enough at that fixed $\tau$, and take the cutoff large. The determinant correction is used in the original positive angular trial only. The forced Haar forest marginal, the nonforest one-link law, and the entropy of the selected vertex subsets use the original open box. The periodic completion supplies a deterministic determinant comparison and is never sampled.

Let $C_h$ denote the resulting entropy ceiling $2^{-h}\log a_h-12/56^4$ evaluated with $a_0=8$. The stronger sum over pairs may replace the single subtraction. The same forest estimate has a strictly negative box exponent whenever some fixed $\lambda>0$ satisfies
$$
 2\lambda u+C_h-3\log(1+4\lambda/3)<0 .
$$
Writing $y=1+4\lambda/3$ gives the threshold $u<2/x_h$, where $x_h>1$ is the unique root of $\log x_h-C_h/3=1-1/x_h$. The bound for a fixed bare mass coefficient is $0\le b_0<u$. One may take an infimum of the ceilings over fixed finite depths before choosing a strict mass margin. The proof gives neither an endpoint estimate nor a cutoff-dependent depth.

### The thermodynamic entropy maximizer

On the even periodic rectangle assign to the positive $\mu$-bond from $x$ the orthogonal transport $(-1)^{\sum_{\nu<\mu\;\mathrm{coordinate\ axes}}x_\nu}I$. Every unit plaquette is $-I$ and every straight two-step transport is $I$. Thus $A^2=8I+A_{\mathrm{flat}}$, with $A_{\mathrm{flat}}$ the ordinary axial adjacency on all child sublattices. Its normalized parental entropy is one half the scalar momentum average of $\log(a_1-2\sum_{\mu\;\mathrm{coordinate\ axes}}\cos k_\mu)$ at the allowed child momenta. Its limit as all periods tend to infinity is
$$
 C_\pi(a)=\frac{1}{2(2\pi)^4}\int_{[-\pi,\pi]^4}
 \log\!\left(a^2-8-2\sum_{\mu\;\mathrm{coordinate\ axes}}\cos k_\mu\right)\,d^4k .
$$

For an arbitrary connection, keep the first-level entropy loss $S_0/(2va^4)$. Expand the remaining child log determinant about the flat child by the absolutely convergent trace series at $a_1\ge56$. A closed lifted word $w$ of length $n$ contributes its rooted color trace deficit $2-\operatorname{tr}U_w=\|I-U_w\|_{\mathrm F}^2/2$. By commuting a step to an inverse, deleting the pair and repeating, the lifted word reduces using at most $n^2/4$ elementary child faces. Indeed at length $2k$ this procedure needs at most $2k-2$ swaps. At $n=4$ at most one face is needed. The product identity above and invariance under conjugation bound a word using $m$ faces by $m$ times the sum of their squared defects. Summing over translations of this one word gives
$$
 \sum_{x\;\mathrm{starting\ sites}}\|I-U_{w,x}\|_{\mathrm F}^2\le16m^2 S_0 .
$$
Each fixed shifted child face contributes at most $16 S_0$ after translation since its four unit faces occur with multiplicity four. Summing the at most $8^{n-1}$ lifted closed words, including the parental factor $1/(8vn a_1^n)$ multiplying the sum of squared word defects, gives the upper entropy excess over the flat child
$$
 \frac{S_0}{v}\left[\frac{256}{a_1^4}
 +\frac{20}{19}\frac{216}{64}\left(\frac{8}{a_1}\right)^6\right]
$$
from contractible words. The even terms from $n\ge6$ are bounded by $n^3(8/a_1)^n/64$ times $S_0/v$; the ratio of successive terms is at most $64/(27\cdot49)<1/20$. For the four-step term one can replace $256$ by $4$: each nontrivial elementary face has four roots and two orientations. At $a=8$ the larger bracket is $2011/35765296<1/(2\cdot8^4)$. After multiplication by $a^4$ each term decreases for $a\ge8$. The first pinching loss therefore absorbs all contractible terms.

Let $L'$ be the least child side length. Noncontractible closed words have length at least $L'$, and their trace deficit is at most four. Counting at most $8^n$ words from each starting site bounds their total normalized contribution by
$$
 \sum_{\substack{n\ge L'\\\mathrm{walk\ lengths}}}\frac{(8/a_1)^n}{n}
 \le\frac{(8/a_1)^{L'}}{L'(1-8/a_1)} .
$$
Hence the thermodynamic supremum is exactly $C_\pi(a)$. At fixed finite periods a commuting flat rotation with nontrivial global holonomy can be multiplied onto the displayed $\pi$ connection. Its unit plaquettes still equal $-I$, while its child receives a strictly positive winding-word contribution. The vanishing winding remainder is necessary for the thermodynamic claim. The earlier open-rectangle comparison applies with fixed divisibility by four and $a>8$, after which $a\downarrow8$ gives $C_\pi(8)$. Replacing $C_h$ by this value gives the same strict forest gate. The argument concerns an extremum over connection fields and supplies no probability lower bound for sampling a maximizing field.

[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md
