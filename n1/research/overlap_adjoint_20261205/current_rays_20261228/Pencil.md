# Two derivatives per layer and the exact sampling cost

Use Taylor coefficients in [the first differential](README.md). Restrict every vector to one unit color $e$. Thus $c(z)=e x(z)$ with $x$ an odd scalar series without constant term, and $b(z)=e t$ with $t$ even and constant. Denote this specialization by $R_0$. Every boundary maps to zero. We construct all the possible restrictions at the minimum, including pure products with an explicit choice of derivatives. This proves the lower bound of [Minimum](Minimum.md) independently of its upper bound.

## 1. The three bilinears

Take
$$
 S=\partial_1 c\cdot\partial_2 c,\qquad
 J_i=\partial_i c\cdot b,\qquad B=b\cdot b.
$$
Their jets are closed. To check this, temporarily restore the constant term of $c$. The differentiated currents and $b$ all transform by the same adjoint action, which cancels in the color contractions. The identity holds at each order before setting the constant term to zero. For multi-indices $A$ and any $i$ with $A_i>0$, write
$$
 S_A=\frac{\partial^A S}{A!},\qquad
 Z_A=\frac{\partial^{A-e_i}J_i}{A!}.
$$
Here the subscript on $S$ may also be zero. Restriction gives
$$
 R_0 B=t^2,\qquad R_0 Z_A=t x_A,\qquad
 R_0 S_A=\sigma_A=\sum_{U<V,\ U+V=A+(1,1)}\det(U,V)x_Ux_V.       \tag{P1}
$$
Order positive indices by total degree and then first coordinate. In (P1) the two ways of assigning the derivatives to the odd factors give the determinant, including its sign.

With $r=D_{d-1}+s$, $D_m=m(m+3)/2$, $1\le s\le d+1$, let $c(r)$ denote the sum of the first $r$ positive orders, with $m+1$ letters of order $m$. The scalar exterior words of this cost fill every layer below $d$ and choose $s$ of the $d+1$ available letters in layer $d$. We first construct all these words at even $r$ using only $S_A$. We work over characteristic zero.

## 2. The two derivatives

Use the empty word and $\sigma_0$ as the base cases. Suppose $d\ge2$ and $s\le d$. Begin with the smaller even length
$$
 r'=D_{d-1}-s=D_{d-2}+d-s.
$$
By induction we can choose the $s$ missing letters of order $d-1$ arbitrarily, with all lower orders filled. Write $l_v=x_{(v,d-1-v)}$ and $e_u=x_{(u,d-u)}$. Multiply by
$$
             (a\,\sigma_{(d-2,d-1)}+b\,\sigma_{(d-1,d-2)})^s .     \tag{P2}
$$
Every summand has the minimum cost since each new pair costs $2d-1$. An exterior monomial surviving at the minimum cannot use any order above $d$. Thus each pair has one letter in each of the two layers. For $v=d-1-i$, the possible partners form the vector
$$
       a A_i e_i+b B_i e_{i+1},\quad
       A_i=dv-(d-1)i,\quad B_i=dv-(d-1)(i+1),\quad 0\le i<d.        \tag{P3}
$$
Neither coefficient vanishes. A vanishing determinant between these consecutive orders can occur only on a common axis. The required coordinate sum excludes both axes. Up to the fixed ordering sign and $s!$, (P2) wedges these vectors for the chosen holes. The choice of $e_u$ for a basis vector here is independent of the unit color $e$.

**Rank for any number of samples.** For $k$ distinct ratios $[a:b]$ and arbitrary inputs of length $r'$, the span at the next layer has dimension
$$
 \binom{d+1}{s}-
 \begin{cases}
  \binom{d+1-k}{s-k},&0\le k\le s,\\
  0,&k\ge s+1 .
 \end{cases}                                                     \tag{P4}
$$
In particular $s+1$ pure powers suffice, and fewer cannot work in this scheme. One arbitrary fixed linear combination of all jets of $S$ of cost $2d-1$, raised to the $s$th power, also has rank at most $\binom d s$. Indeed it maps the $d$ possible holes into a single subspace of dimension at most $d$.

To prove (P4), rescale the $e_i$ successively by nonzero constants so the row (P3) becomes a nonzero multiple of $a e_i+b e_{i+1}$. Its $d$ rows span a hyperplane $H_{a,b}$ with annihilator
$$
                (b^d,-ab^{d-1},\ldots,(-a)^d).
$$
Any $k\le d+1$ distinct ratios give independent annihilators by the Vandermonde determinant, also when $b=0$. Complete them to a basis of the dual. In the corresponding primal basis, the span of the $\Lambda^s H_{a,b}$ contains precisely the exterior basis vectors missing at least one of the first $k$ positions. Counting the rest proves the formula. More generally any $k\le s$ hyperplanes miss at least that many dimensions, since their annihilators have rank at most $k$ and wedging a basis of their span into any complementary $(s-\mathrm{rank})$-vector kills all these samples.

## 3. A basis construction without choosing sample points

One can work directly with products of the two coordinate derivatives. Given $T\subset\{0,\ldots,d\}$ of size $s\le d$, choose a gap $g\notin T$. For each $u\in T$ choose the lower hole
$$
                v=d-1-u+\mathbf 1_{u>g}.
$$
They are all distinct. Use as many copies of the first derivative in (P2) as there are $u<g$, and copies of the second for $u>g$. The desired coefficient has absolute value
$$
       s_-!\,s_+!\prod_{u\in T}\left|dv-(d-1)u\right|,
       \qquad s_-=\#\{u<g\},\quad s_+=s-s_- .
$$
In every other assignment the same $s_+$ unit increments are distributed over the distinct integers $d-1-v$. Giving them to the largest $s_+$ is the unique way to maximize the sum of the output squares. This is exactly the prescribed assignment. All other nonzero coefficients therefore have smaller sum of squares at the same first-coordinate sum. Solve in increasing order of this integer. This is a triangular construction using prescribed lower wedges, which themselves can be linear combinations of products.

For $s=d+1$ and $d\ge2$, begin at $r-2$ and omit the two indices $(0,d),(1,d-1)$. Multiplication by $\sigma_{(0,2d-2)}$ fills them with coefficient $-d$ up to the exterior ordering sign. No other pair can contribute. These steps prove the induction for even $r$. For odd $r$ and odd $h$ omit one chosen top letter $A$ and restore it with $Z_A$. Supply the remaining even letters in pairs by $B$. Odd $r+h$ gives no invariant on the axis, since a color rotation can change $e$ to $-e$.

The construction also handles $h$ different labeled adjoint factors, each used once. Take the coefficient of $\lambda_1\cdots\lambda_h$ after substituting $b=\sum\lambda_i b_i$ and divide by $h!$. Restriction gives the same word times $\prod t_i$.

## 4. Checks and scope

The [integer checker](pencil.py) differentiates the two factors separately, constructs the alternating products and uses primitive integer column operations over $\mathbb Q$. It checks (P4) for 154 choices of $(d,s,k)$ up to $d=8$. Through $d=12$ it verifies 16,354 nonzero leading coefficients and 25,843 strictly smaller terms. Deleting the last link at $d=5$ reduces the degree-one span from six to five. See the [output](pencil.txt). The proof of (P4) does not use a finite rank computation.

The sample count is for the powers in (P2), with every allowed lower wedge available. The mixed construction in §3 uses two individual derivatives at each nonfinal layer. Neither count prescribes the number of physical measurements or a cutoff-independent bound on the coefficients.
