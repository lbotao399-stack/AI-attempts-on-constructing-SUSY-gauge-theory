# Low mass coefficients for actual Wilson insertions

For a regular link configuration use the oriented gluino polynomial $P$
with $P(1)=1$, and write $A_r(P)=\sum_{j=0}^r [m^j]P$. For any ordered
word of length $h$, [MinorShort](MinorShort.lean) proves
$$
 |\operatorname{amplitude}(\mathrm{word})|
 \le \sqrt{A_{\lfloor h/2\rfloor}(P) A_{\lfloor h/2\rfloor+1}(P)}.
$$
An odd word gives exactly zero. For example a four-generator word needs
only coefficients through degree three, in place of the degree eight
bound from [MinorPrefix](MinorPrefix.lean). The result also applies when
the massless Pfaffian vanishes.

## Why the shorter truncation works

Use the eigenvalues $0\le d_i\le1$ of the massless Gram operator. In
the same diagonalizing frame used for the principal minor,
$$
 P(X)^4=\prod_i [d_i+(1-d_i)X^2].
$$
For every spectral subset $s$ omitting at most $2r$ indices,
[MassPacket](MassPacket.lean) proves
$$
 \prod_{i\in s}d_i\le [A_r(P) A_{r+1}(P)]^2.
$$

Choose a minimum $a$ of the remaining eigenvalues. If all are one the
claim is immediate. Otherwise a real irreducible factor $q$ of
$a+(1-a)X^2$, normalized at one, divides $P$. There are two cases.

* At $a=0$, $q=X$ and $q^4$ accounts for two identical Gram factors.
* At $0<a<1$, $q=a+(1-a)X^2$ and $q^4$ accounts for four such factors.

Write $P=qR$ and $e=\deg q$. The proof extracts $2e$ copies of the
minimum directly by polynomial divisibility. If the chosen subset uses
a removed copy, replace it with any available omitted eigenvalue outside
the block. This can only increase the product. Once $r\ge e$ the new
omission count is at most $2(r-e)$, and coefficient positivity gives
$A_{r-e}(R)\le A_r(P)$ and $A_{r+1-e}(R)\le A_{r+1}(P)$.

There is one partially omitted block to check when $r=1$ and $e=2$.
At least two copies of $a$ remain in the subset. Its product is bounded by
$a^2 R(0)^4$, while $A_1(P)\ge aR(0)$ and $A_2(P)\ge R(0)$.
For zero omissions one can use the constant coefficient directly.
Averaging with the squared matrix elements of the exterior power of the
unitary frame preserves the bound. Taking the fourth root gives the word
estimate. No inverse eigenvalue is taken.

## Mixed columns and integration

Each bilinear row can contribute two generators, including the option
of taking its constant subtraction. A strength row contributes one.
For $b$ bilinears and $s$ strength rows, a parity-preserving mixing matrix
therefore permits $r=b+\lfloor s/2\rfloor$. With arbitrary mixing, $k$
fields permit $r=k$. The product of absolute row sums with the existing
field factors is retained.

Cauchy–Schwarz on the original Wilson measure places the geometric mean
**outside** the integral. [ShortWilson](ShortWilson.lean) bounds the
normalized reading by the same row factor times
$$
 \frac{\sqrt{(\sum_{j=0}^r a_j)(\sum_{j=0}^{r+1} a_j)}}{a_0},
 \qquad a_j=\int [m^j]P_U\,d\mu(U).
$$
The denominator is the actual massless partition function. A fixed
compact joint test costs an additional constant independent of spacing
in $(0,1]$ and of the side length. The coefficient sums include $a_0$.
Consequently this absolute estimate alone cannot offset diverging field
renormalizations. Cancellations or more local estimates are needed for
the cutoff limit. No uniform spectral gap enters the argument.
