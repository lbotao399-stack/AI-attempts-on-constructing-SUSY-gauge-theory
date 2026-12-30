# The rank price at one draw

## 1. What stays on the fine space

Fix an admitted history at mass $0<m<1$. The counting norms
are the complex Hilbert norms. Use a massless fine half-overlap
$D$, with $D^\dagger D=D D^\dagger=(D+D^\dagger)/2$,
$D_m=D+m(1-D)$ and $K=(1-D)D_m^{-1}$. Let $E_c$ be the whole
spectral projector of $D^\dagger D$ at $c^2$. An interval
below is an interval of heights $c$, including ties together.

Fix a positive complete old tag $I$ at a retained stop $s$.
Denote its rows by $U$. The centered conditional response is
the matrix of [Conditioning (2)–(4)](../mass_gap_u07_complete_source_rank_20261229/conditioning.md),

$$
       T=K-KU^\dagger(UKU^\dagger)^{-1}UK,\qquad
       \operatorname{rank}(K-T)\le h=2|I|.
$$

On a zero weight no inverse of the old Gram is needed. A
zero or singular unconditioned $K$ is allowed. In the Lean
[Draw](Draw.lean) the old rows can be padded with zeros to
any common $h$ and the inverse is extended by zeros there.
The rank calculation applies even without testing that
inverse. Its particular value above is needed for Gaussian
elimination and the positive four-slot reading.

Keep $k$ test pairs of rows $f_i,g_i$ of chiralities $-,+$
and their charge partners $f_i',g_i'$. Put $J=C^{-1}$
and use the $k$-by-fine matrices with rows

$$
     F_i=\sqrt{1-m}\,f_i,\qquad
     G_i=\sqrt{1-m}\,(J g_i^T)^\dagger.
$$

Thus $F\Gamma=-F$ and $\Gamma G^\dagger=G^\dagger$.
This convention incorporates both physical slot factors.
For $A(f,g)=(1-m)fT J g^T$ let $Z=FTG^\dagger$,
$Y_{ij}=A(f_i,g_j')$ and $S=\operatorname{tr} Z$.
Here $Z_{ij}=A(f_i,g_j)$. Denote by $P_{ij}$ the negative
of the four-slot Pfaffian on $f_i,f_i',g_j,g_j'$ and by
$W_{ij}$ the Pfaffian on $f_i,g_i,f_j',g_j'$ with positive
sign. Both use $A$. Then

$$
 \begin{aligned}
 p_i &=m\|(FT)_i\|^2,\qquad q_j=m\|(GT)_j\|^2,\\
 P_{ij}&=p_iq_j+|Z_{ij}|^2+|Y_{ij}|^2,\\
 W_{ij}&=Z_{ii}\overline{Z_{jj}}-X_{ij}V_{ij}
                   +Y_{ij}\overline{Y_{ji}},\\
 X&=-m(FT)(FT)^\dagger,\qquad V=(m(GT)(GT)^\dagger)^T.
 \end{aligned}                                                       \tag{1}
$$

Indeed $J(g_j')^T=g_j^\dagger$ for the positive rows and
$g_j''=-g_j$, so $G_j=-\sqrt{1-m}\,g_j'$. Its Gram is
the complex conjugate of the Gram on the original positive
rows by partner symmetry of $T$. This explains the transpose
in $V$. The two same-chiral entries use
$\operatorname{Re}T=mTT^\dagger$ and
$T^\dagger=\Gamma T\Gamma$. The other signs follow in
upper triangle order $12,13,14,23,24,34$, using
$A(f',g')=\overline{A(f,g)}$ and
$A(f',g)=-\overline{A(f,g')}$.
See [Rank §1](../overlap_adjoint_20261205/ObserverRank/rank.md)
for the identities before conditioning and Conditioning
§§1–2 for their inheritance. In particular $P_{ij}\ge0$.

Write $b=\sum_{ij}P_{ij}$, $w=\sum_{ij}W_{ij}$. By (1),

$$
 \|Z\|_{\rm HS}^2 + m^2\|FT\|_{\rm HS}^2\|GT\|_{\rm HS}^2
       +\|Y\|_{\rm HS}^2=b,\qquad
       \big|\,|S|^2-w\big|\le b.                                   \tag{2}
$$

For the last estimate use $|X_{ij}V_{ij}|\le
\sqrt{p_i q_j p_j q_i}$ and twice the product at most
the sum of the squares on the other term. These are
[Pairs](Pairs.lean), [Interlace](Interlace.lean) and
[Rows](Rows.lean). Both prices in (2) use the same
original unnormalized complete reading.

## 2. A factorization below the lower edge

For $0\le u\le 1/2$, $0<v$ and $u\le v$ put

$$
   L=\sum_{c<u}E_c,\qquad E=\sum_{u\le c<v} E_c,\qquad
   H=\sum_{v\le c}E_c,\qquad R=\sum_{c<u}(1-c^2)^{-1}E_c .
$$

Take $X_0=-R D(1-D^\dagger)$. We have

$$
      \|X_0\|\le2u,\qquad
      FLKG^\dagger=(FK) X_0 (GK)^\dagger .                         \tag{3}
$$

Indeed $\|RD\|\le2u$ by $c/(1-c^2)\le2u$ on this
range and $1-D$ is contractive. For the identity,
$R(1-D)(1-D^\dagger)=L$ by the circle. Also
$KD=(1-mK)(1-D)$ and $K+K^\dagger=2mKK^\dagger$,
so $KX_0K^\dagger=mLKK^\dagger-LK^\dagger
=L(K-K^\dagger)/2$. The height masks commute with $K$
and $\Gamma$. Use $K^\dagger=\Gamma K\Gamma$ and the
two chiralities to conclude. [Factor](Factor.lean),
[Slice](Slice.lean) and [Original](Original.lean)
prove (3) at the actual gauge matrix. In particular (3)
does not replace $L$ by a projector of $T$.

## 3. One projection after the approximation is chosen

Let $M=FEKG^\dagger$. Let $\mu$ be any complex number.
Suppose $M$ admits an approximation $W$ of rank at most
$r$ with

$$
    \sup_{\|P\|\le1}|\operatorname{tr}(P(M-W))|
                  \le|\mu|/2 .                                    \tag{4}
$$

The supremum is the trace norm by singular value decomposition.
Only the individual inequalities in (4) will be needed.
Exact rank $\operatorname{rank}E\le r$ implies (4) with $W=M$.
Use an upper error $\delta$ satisfying
$|\operatorname{tr}(PFHKG^\dagger)|\le\delta$ for every
contraction $P$.

Choose $P$ to be orthogonal projection onto the complement
of the **sum of the three ranges** of $F(K-T),G(K-T),W$.
Thus $P W=0$, $PFK=PFT$, $PGK=PGT$ and
$\|1-P\|_{\rm HS}^2\le2h+r$. This use of both old ranges
is essential. The projection is on test indices. It is
eliminated on each draw, so no measurable choice of $W$
or $P$ is needed.

Split the trace into

$$
 S=\operatorname{tr}((1-P)Z)+\operatorname{tr}(PFLKG^\dagger)
      +\operatorname{tr}(P(M-W))+\operatorname{tr}(PFHKG^\dagger).
$$

The first term has square at most $(2h+r)b$ by (2).
By (3), inserting the same $P$ at the other end by
cyclicity, the second term equals
$\operatorname{tr}(PFT X_0(PGT)^\dagger)$. Its modulus
is bounded both by

$$
       j\sqrt b\quad(2u\le j m),\qquad
       u D_1,\quad D_1=\|FT\|_{\rm HS}^2+\|GT\|_{\rm HS}^2 .
$$

The first uses the product term in (2), the second uses
twice a product at most the sum of the squares.
In particular the first bound can be useful even if
$D_1$ contains a pole. With (4) this yields the two
estimates

$$
 \begin{aligned}
 |\mu|^2/16&\le|S-\mu|^2+(2h+r+j^2)b+|\mu|\delta,\\
 |\mu|^2/16&\le|S-\mu|^2+(2h+r)b+|\mu|(\delta+uD_1).               \tag{5}
 \end{aligned}
$$

For example multiply $|\mu|/2\le |S-\mu|+
\sqrt{(2h+r)b}+j\sqrt b+\delta$ by $|\mu|$ and
use $|\mu|a\le|\mu|^2/8+2a^2$ on each of the first
three terms. See [Three](Three.lean), [Tail](Tail.lean),
[Approximate](Approximate.lean) and [Linear](Linear.lean).

## 4. Replacing both rows only in the upper error

Let $A,B$ be arbitrary comparison matrices for $F,G$.
The actual field has $\|HK\|\le1/v$ and $HK=KH$.
Cyclic trace and Hilbert–Schmidt Cauchy–Schwarz permit

$$
     \delta=\|A\|_{\rm HS}\|B\|_{\rm HS}/v+
          \|(F-A)K\|_{\rm HS}\|G\|_{\rm HS}
                +\|A\|_{\rm HS}\|(G-B)K^\dagger\|_{\rm HS}.       \tag{6}
$$

Split $FHKG^\dagger$ first at $A$, then at $B$, keeping
the two inverse differences as indicated. Normality makes
the last norm equal to $\|(G-B)K\|_{\rm HS}$.
[Transfer](Transfer.lean) and [High](High.lean) prove
the common estimate. No factor of $k$ is needed outside
the Hilbert–Schmidt norms. The comparison does not enter
$M$, $T$, or the source measure.

On any measurable event where (4) holds almost everywhere,
integrate either price in (5) over **the whole finite
measure** on the right and use just the event mass on
the left. By (2) the variance integral is at most

$$
   \operatorname{Re}\int w -2\operatorname{Re}
       \left(\overline\mu\int S\right)
        +|\mu|^2\int1+\int b .                                    \tag{7}
$$

[Estimate](Estimate.lean) uses the precise linear combination
in (7). In particular the centering constant need not be the
mean under the tagged measure.
