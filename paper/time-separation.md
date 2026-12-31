# What survives after removing all equal-time pairs?

[Massless susceptibility](susceptibility.md) · [Removing any fixed number of slices](time-tail.md) · [Wilson square](regulator.md) · [Exact tests](check_time_separation.py)

Take the opposite-chirality bilinears $B_\pm$ of the
[massless integral](chiral-weights.md), including the subtraction of
six. Let $N\ge3$ be the matter period. Assume a nonnegative gauge
weight, a positive integrated vacuum and a fine plaquette cap
$1/1000$ on its support. For either cutoff,

$$
 \boxed{\frac{1}{N^4}
 \sum_{\substack{x,y\ \text{matter sites}\\x_3\ne y_3}}
 \langle B_+(x)B_-(y)\rangle >\begin{cases}1/12& N=3,\\ 1/10& N\ge4.\end{cases}}
$$

Component 3 is time. Removing an entire time slice at each $x$
discards the contact and every spatial separation at that time.
The bound still permits a contribution from neighboring time slices.
It is a written finite-volume result.

## From the inverse to the overlap matrix

Write $D$ for the overlap matrix. Take $S=D^{-1}-1$ only at an
invertible field. Then $S^\dagger=-S$ and $S$ changes chirality.
In the [massless gauge probability](susceptibility.md#the-finite-identity-and-the-singular-contribution)
these fields have full measure. The physical numerator also
includes a nonnegative contribution at singular fields.

For a symmetric nonnegative weight $w(x,y)$, interchange $x,y$ in
one of the two chiral blocks. The factor two in the pair formula
then gives

$$
\begin{aligned}
 &\sum_{\substack{x,y\\\text{matter sites}}}w(x,y)
      \langle B_+(x)B_-(y)\rangle\\
 &\qquad\ge
 2\,\mathbb E\sum_{\substack{x,y\\\text{matter sites}}}
 w(x,y)\|P_+S(x,y)P_-\|_{\rm HS}^2
 =\mathbb E\sum_{\substack{x,y\\\text{matter sites}}}
 w(x,y)\|S(x,y)\|_{\rm HS}^2 .
\end{aligned}
$$

Here $P_\pm=(1\pm\gamma_5)/2$ and $\|M\|_{\rm HS}^2=\operatorname{Tr}M^\dagger M$.
Keep the gauge probability fixed. For a real measurement mass
$0<m\le1$ use $D_m=m+(1-m)D$ and the two matrices

$$
 B=D D_m^{-1}=(1+mS)^{-1},\qquad
 A=(1-D)D_m^{-1}=SB,\qquad B=1-mA .
$$

Since $(1+mS)^\dagger(1+mS)=1+m^2 S^\dagger S$, $B$ is a contraction.
For a scalar site multiplier $h$, the commutator $[h,B]$ is
$-m B[h,S]B$. It follows that

$$
 [h,A]=B[h,S]B,\qquad
 \sum_{\substack{x,y\\\text{matter sites}}}|h(x)-h(y)|^2
 \|A(x,y)\|_{\rm HS}^2
 \le \|[h,S]\|_{\rm HS}^2 .
$$

For the indicators of all time slices, the sum of the squared
differences is $2\mathbf1_{x_3\ne y_3}$. At $m=1$, $A=1-D$.
The desired sum therefore bounds from below the sum of squares of
all unequal-time blocks of $D$, with the same factor $1/N^4$.
We need only the blocks with time difference $1$ or $-1$ modulo $N$.

## Only one spin trace survives

Let $d=12N^4$. Use the [signed unitary shifts and spin matrices](regulator.md#3-the-lower-bound-without-a-square-root-loss)
of Steps 2 and 3. Put $W=\gamma_5 H_W$ for the Wilson matrix and
$V=2D-1=W|H_W|^{-1}$ for its unitary polar factor. The spin-scalar
part of $H_W^2$ is

$$
 Q=1+\sum_{\substack{i<j\\\text{axis pairs}}}(l_i l_j+l_j l_i),
 \qquad l_i=1-\frac{T_i+T_i^\dagger}{2},
 \qquad s_i=\frac{T_i-T_i^\dagger}{2\mathrm i}.
$$

The fine bound gives $\epsilon=8/1000=1/125$ for every commutator
of signed shifts on distinct axes. Hence $Q\ge(1-12\epsilon)1$
and $H_W^2\ge(1-30\epsilon)1$. We first show

$$
 \|V-WQ^{-1/2}\|_{\rm HS}<\frac{\sqrt d}{100}.
$$

For an unordered pair $i,j$ the three terms in $H_W^2-Q$ have spin
factors $\mathrm i\gamma_j,\mathrm i\gamma_i,\gamma_i\gamma_j$.
Their mixed spin traces vanish. Each commutator $[l_i,s_j]$,
$[l_j,s_i]$ or $[s_i,s_j]$ has four terms with coefficients of
modulus $1/4$ multiplying signed shift commutators. The four
displacements $\pm e_i\pm e_j$ are distinct modulo $N$ and separate
the six pairs as well. Here $e_i$ denotes one matter step.
Each signed commutator has squared Hilbert–Schmidt norm at most
$d\epsilon^2$. Thus

$$
 \|H_W^2-Q\|_{\rm HS}^2
 \le 6\cdot3\cdot4\cdot\frac{d\epsilon^2}{16}
 =\frac{9d}{31250}.
$$

The two positive square roots need not commute. In a left eigenbasis
of $|H_W|$ and a right eigenbasis of $\sqrt Q$, each entry of
$|H_W|-\sqrt Q$ is multiplied by the sum of the eigenvalues in

$$
 |H_W|(|H_W|-\sqrt Q)+(|H_W|-\sqrt Q)\sqrt Q=H_W^2-Q.
$$

These eigenvalues exceed $87/100$ and $95/100$, respectively.
Use $V-WQ^{-1/2}=V(\sqrt Q-|H_W|)Q^{-1/2}$ and

$$
 \left(\frac{95}{100}\frac{182}{100}\frac1{100}\right)^2
 -\frac9{31250}=\frac{109441}{10^{10}}>0 .
$$

To test the two neighboring slices take $F=\mathrm i\gamma_3 s_3$.
Its squared norm is $\operatorname{Tr}s_3^2=d/2$ since a two-hop
path does not close. From $W=-1+\sum_{i\ {\rm axes}}(l_i+\mathrm i\gamma_i s_i)$,

$$
 \operatorname{Tr}F^\dagger W Q^{-1/2}=\operatorname{Tr}s_3^2 Q^{-1/2}.
$$

## The one winding correction

The constant part of $Q$ is $13$, its single shifts are
$-3(T_i+T_i^\dagger)$ for each axis, and the other terms move
along two axes. Since $s_3^2=1/2-(T_3^2+T_3^{\dagger 2})/4$,
the only extra returns occur for $N=3$.

$$
 \frac{\operatorname{Tr}s_3^2 Q}{d/2}
 =13+\mathbf1_{N=3}\frac{3}{d}\operatorname{Re}\operatorname{Tr}T_3^3
 \le \begin{cases}16&N=3,\\13&N\ge4.\end{cases}
$$

The seam sign is inside $T_3^3$. In a diagonal basis of $Q$, the
diagonal entries of $s_3^2$ are nonnegative and sum to $d/2$.
The tangent-line bound for $u^{-1/2}$ therefore gives

$$
 \operatorname{Tr}s_3^2 Q^{-1/2}
 \ge\frac d2\left(\frac{\operatorname{Tr}s_3^2 Q}{d/2}\right)^{-1/2}.
$$

Divide the real trace pairing of $F$ with $V$ by $\|F\|_{\rm HS}$.
Cauchy–Schwarz sees only the blocks on which $F$ is supported.
On these blocks $D=V/2$. Consequently

$$
 \frac1{N^4}\sum_{\substack{x,y\ \text{matter sites}\\
          y_3-x_3=\pm1\bmod N}}\|D(x,y)\|_{\rm HS}^2 >\begin{cases}
 3(1/\sqrt{32}-1/100)^2>1/12&N=3,\\
 3(1/\sqrt{26}-1/100)^2>1/10&N\ge4 .
 \end{cases}
$$

In particular $1/32-(1/6+1/100)^2=7/180000$. For $N\ge4$ use
$1/\sqrt{26}>37/200+1/100$. This proves the stated inequalities.
The restriction to neighboring slices belongs to the **overlap**
matrix. The massless pair bound sums all unequal times.

For any nonzero lattice frequency $\theta=2\pi j/N$ modulo $2\pi$,
take $h(x)=e^{\mathrm i\theta x_3}$ instead. Dividing the commutator
inequality by two gives the same lower bounds multiplied by
$1-\cos\theta$ for the pair sum weighted by
$1-\cos(\theta(x_3-y_3))$. The [small-frequency limit](time-tail.md#the-response-at-small-frequency)
improves this test as the cutoff is removed.
