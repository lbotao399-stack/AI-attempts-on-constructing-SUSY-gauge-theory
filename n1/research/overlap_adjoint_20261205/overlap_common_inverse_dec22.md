# Removing the quadratic scalar from the mixed overlap determinant

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

## 1. Pairwise upper bound

Use [the two masses and the test set (1)–(7)](overlap_common_coordinates_dec22.md)
at **e49c89e5932b0bc50949be6ce78ba9afe921b57a**.
Suppress the label $v=m,0$ on the two unitaries and their
averages. Write
$$
 \begin{aligned}
 D_1&=\widehat Z_X-\widehat Z_Y,\quad U=\Delta_X-\Delta_Y,\quad
 Q=R^\dagger R-Z^\dagger Z=-U^\dagger U-
                       (D_1^\dagger U+U^\dagger D_1)/2,\\
 K_v(X,Y)&=p_{XY,v}/\sqrt{p_{XX,v}p_{YY,v}}
                 =|\det(R Z^{-1})|^{1/2},\qquad G_v=\operatorname{Tr} Q/4 .
 \end{aligned}
$$
Here $D_1$ denotes just the background difference in this proof.
Use the [thermal identity (2)](overlap_terminal_relative_dec20.md).
On the **whole** set of pairs at a common $\xi$,
$$
        \boxed{\quad K_v\le \exp(G_v+C H_0).\quad}                  \tag{1}
$$
Indeed by (2) in the coordinate estimate,
$\|Q\|_1\le C H$, using the Hilbert–Schmidt product through
frequency $J$ and paying $C H_0$ for the trace tail.
Up to trace error $C H_0$ we can compress $Q$ on both sides to
frequency $2J$. For the cross terms use also
$\|(1-P_{2J})D_1^\dagger P_J\|_1\le C A J e^{-cJ}$ from
[crossing (3)](overlap_crossing_weight_dec20.md) and the frequency
diagonal $Q_{\rm H}$. Increase the constant in $J$ once for all.
With $P=P_{2J}$ we have
$$
                   \|D_1 P\|_4^4\le C J A L^3/\beta^2+C A\beta^{-10}.
$$
To see this use the full doubled angular resolvent difference as
in coordinate §3 at Schatten order four, keeping the exponentially
small distant operator error and counting at most $C A J$ input
slots. Near differences have fourth power at most
$C A L^3/\beta^2$ by (1) there. Multiplication by a single
coefficient followed by a frequency shift costs its fourth
power times $C J$, and summation in the fourth norm uses
exponential coefficient decay.

Since $Z^\dagger Z=1-D_1^\dagger D_1/4$ and
$\|Z^{-1}\|\le1+\sqrt2$, the compression of
$(Z^\dagger Z)^{-1}-1$ lies between zero and
$C P D_1^\dagger D_1 P$. Its Hilbert–Schmidt norm is at most
$C\|D_1P\|_4^2$. Now $\|Q\|_{\rm HS}\le C\sqrt H$ by its trace
and operator bounds. Thus
$$
 |\operatorname{Tr} Q[(Z^\dagger Z)^{-1}-1]|
             \le C(H_0+\sqrt H\|D_1P\|_4^2)\le C H_0 .             \tag{2}
$$
Use $K_v^4=\det(1+Z^{-\dagger}Q Z^{-1})$ and
$\log(1+x)\le x$ for $x>-1$ to get (1), also true at zero.

## 2. Separating the trace class error

Put
$$
 \kappa=\alpha/100=1/100000,\qquad H_1=A\beta^{-1-\kappa}.
$$
Partition the tested halves at common $\xi$ into at most
$e^{C H_0}$ classes. On the first $L$ spatial layers at
both ends mark positions where $|U_j(e)-w_e|>\beta^{-1/8}$.
There are at most $C A L^3\beta^{-3/2}$ marks by (1) of the
coordinate estimate. Record the subset of positions and a
cell of diameter $\beta^{-1/8}$ containing each marked
quaternion, using $C\beta$ cells per position. By the binomial
bound on subsets of $C A L$ positions the log count is at most
$C A L^3\beta^{-3/2}\ell\le C H_0$. The cells are measurable.
Within a class all first $L$ link differences are bounded by
$2\beta^{-1/8}$. In the rest of this note choose one reference
$*$ in that class and work on its members. We do not join
unrelated gauge fields outside the common split.

For an individual member define
$$
 \begin{aligned}
 B_X&=(\widehat Z_X-\widehat Z_*)/2,\qquad
 V_X=\beta^{-1/2}\mathcal D_*(a_X-a_*),\\
 s_X&= B_X\widehat Z_*^\dagger,\qquad
 C_X=s_X(1+s_X)^{-1}+B_X(\widehat R_*^\dagger-\widehat Z_*^\dagger),
       \qquad L_X=V_X\widehat R_*^\dagger,\qquad T_X=C_X+L_X .
 \end{aligned}                                                       \tag{3}
$$
Here $L_X$ is an operator, distinct from the integer depth $L$.
Use untrimmed link coordinates $a_X$ in (3). The analogous
matrices of $Y$ use the same reference. On real samples
$$
 \begin{aligned}
 \|B_X\|+\|V_X\|+\|C_X\|+\|L_X\|&\le \beta^{-0.11},\\
 \|L_X\|_{\rm HS}^2&\le C H,\qquad \|\Lambda L_X\|_1\le C A\beta .
 \end{aligned}                                                       \tag{4}
$$
For $B_X$ use the uniform near link bound and the exponentially
small distant operator bound of coordinate §3. For $V_X$ use
(6) there, then (5) and (2) there for the squared norm. It has
output through $P_J$, hence the weighted trace estimate.
For $C_X$ use the unitaries directly.

Define
$$
 \begin{aligned}
 K_X'&=T_X(1-T_X)^{-1},\\
 U_X&=B_X+\Delta_X-\Delta_*-K_X'\widehat R_* ,\\
 R_0&=(1+K_X'+K_Y')\widehat R_*,\quad
 M=R_0^{-1},\qquad R=R_0+U_X+U_Y .
 \end{aligned}                                                       \tag{5}
$$
Here $R_0$ denotes the invertible regular factor, distinct from
the depth used for testing the coordinates. All differences
$U_X$ have finite rank and satisfy
$$
              \|U_X\|_{\rm HS}^2\le C H_0,\qquad
                              \|\Lambda U_X\|_1\le C A\beta^2.       \tag{6}
$$
Indeed let $T'=s_X(1+s_X)^{-1}$ and
$F=T_X-T'=B_X(\widehat R_*^\dagger-\widehat Z_*^\dagger)+L_X$.
In particular $B_X$ is generally **not** finite rank. The two
finite-rank cancellations used here are
$$
  F=2B_X\Delta_*^\dagger+L_X,\qquad
  U_X=\Delta_X-\Delta_*-2s_X\Delta_*
        -(1-T_X)^{-1}F(1+s_X)\widehat R_* .
$$
Indeed $\widehat R_*=\widehat Z_*+2\Delta_*$ and
$s_X\widehat Z_*=B_X$. Each $\Delta$ factors through the
finite lattice and $L_X$ has output through $P_J$. Thus $F$
and $U_X$ are finite rank by the inverse difference below,
even on the infinite boundary space.
We have $\|F\|_{\rm HS}^2\le C H$.
For the first summand compress $\Delta_*^\dagger$ through $J$
up to the trace error of coordinate (2), and use
$\|B_X P_J\|_{\rm HS}^2\le C J A/\beta$ as there.
The trace error has bounded operator norm so also costs $C H_0$
in squared norm. The inverse difference gives
$$
 K_X'=s_X+(1-T_X)^{-1}F(1+s_X).
$$
Replacing the term after $s_X$ by $F$ costs
$C\beta^{-0.11}\sqrt H$ in Hilbert–Schmidt norm by (4).
But $(s_X+F)\widehat R_*=B_X+V_X$ exactly.
This proves the first assertion by coordinate (5).

For the weight, $\widehat Z_*^\dagger$ and $B_X$ are bounded
after conjugation by $\Lambda$ by the exponential coefficient
bound. The conjugated norm of $B_X$ even tends to zero uniformly:
the coefficient at integer $j$ has operator norm at most
$C e^{-c|j|}(\beta^{-1/8}+e^{-cL})$ by the gapped strip
difference, and the frequency weight ratio is at most
$(1+|j|)^{1/8}$. Also
$\|\Lambda\Delta_*^\dagger\|_1\le C A$ by normality of $W_*$
and commutation with the projections and $Q_{\rm H}$.
Thus $\|\Lambda F\|_1\le C A\beta$.
The factor $(1-T_X)^{-1}$ need not have a conjugated norm
estimate from these trace bounds. Instead expand
$(1-T_X)^{-1}=(1+s_X)+(1+s_X)F(1-T_X)^{-1}$
on the **left** of $F$. This and the real operator bounds give
the second assertion in (6).

## 3. The scalar to be kept

With $U'=U_X+U_Y$ put
$$
          F(X,Y)=\det(1+U'M)\exp[-\operatorname{Tr}(U'M)] .
$$
On each class at either mass, for a real $b(X,Y)$,
$$
  \boxed{\displaystyle
    K_v(X,Y)=e^{G_v(X,Y)+b(X,Y)}|F(X,Y)|^{1/2},
       \qquad |b|\le C H_0,\qquad e^{-C H_0}\le |F(X,X)| .}          \tag{7}
$$
For the proof, within a class $\|Q\|_{\rm HS}^2\le C H_0$.
Indeed in $U$ of §1 replace each difference to the reference
by $V_X$ or $V_Y$ with squared error $C H_0$. The other
factor in each product has bounded norm, while the regular
differences and $D_1$ have norm at most $C\beta^{-0.11}$.
Use (2) of the coordinate estimate on $U$.
Consequently $Q_0=R_0^\dagger R_0-Z^\dagger Z$ has the same
squared bound by (5)–(6), and is finite rank. Both $R_0$ and
$Z$ have bounded inverses, so the positive operator
$1+Z^{-\dagger}Q_0 Z^{-1}$ has spectrum in a fixed compact
positive interval. Taylor's inequality for the scalar log gives
$$
 \tfrac12\log|\det(R_0 Z^{-1})|
       =\tfrac14\operatorname{Tr} Q_0 (Z^\dagger Z)^{-1}+O(H_0).
$$
The determinant is defined since $R_0-Z=R-Z-U'$ has finite
rank. Also
$$
 \begin{aligned}
 Q-Q_0&=R_0^\dagger U'+(U')^\dagger R_0+(U')^\dagger U',\\
 M-(Z^\dagger Z)^{-1}R_0^\dagger&=-(Z^\dagger Z)^{-1}Q_0 M .
 \end{aligned}
$$
Thus adding $\operatorname{Re}\operatorname{Tr}(U'M)/2$ to
the log on the left gives $G_v+O(H_0)$ by (2), (6) and the
Hilbert–Schmidt product estimate on $Q_0 M U'$. Factor
$R Z^{-1}=(1+U'M)R_0 Z^{-1}$ to get (7), also at mixed zeros.
On the diagonal $K_v=1$ and $G_v=0$.

## 4. Different analytic radii for the two terms

We specify two lists of scalar coordinates per member for the
operators $C_X,L_X$. At real sample points the lists have values
$t_i(X)$, with weights $\mu_i\ge2$. They satisfy
$$
 \begin{aligned}
 |\mu_i t_i(X)|&\le1/2,&
 \sum_{i\ {\rm variables}}|\mu_i t_i(X)|^2&\le C H_1,&
 \sum_{i\ {\rm variables}}\mu_i^{-p}&\le C H_1 ,
 \end{aligned}                                                       \tag{8}
$$
for $p=\lceil C_4\ell\rceil$ with sufficiently large constant
$C_4$. On the complex unit polydiscs the respective operators
are holomorphic on finite restrictions with
$$
                \|C(t)\|\le C\beta^\kappa,\qquad
                \|L(t)\|\le \beta^{0.05}.                          \tag{9}
$$
The extensions need not be admissible gauge operators. They
only parametrize a row of a finite-rank determinant.

For $C_X$ use separately the coefficients of $P_X-P_*$
in $B_X$ and of the multiplication $s_X(1+s_X)^{-1}$.
Indeed
$$
     s_X=(P_X-P_*)(2P_*-1)|_{E_+\mathcal H},
$$
since $Q_{\rm H}^2=1$ and the two factors of the product
interchange $E_\pm$. Use the same multiplication on the full
space before restriction. Its norm is small there too by the
near and distant operator bounds. The weighted coefficient
squares for either list obey
$$
      \sum_{i\ {\rm entries}} (1+h_i)^{14}|c_i|^2
                                                   \le C A/\beta .
$$
For the second list, the norm given by this weighted square
root is preserved up to a constant on either side by any
multiplier with bounded absolute row and column sums of
coefficients weighted by $(1+h)^7$. This follows by convolution
in frequency, $(1+h_{ij})\le(1+h_{ik})(1+h_{kj})$ along
the product with its frequency additions, and the row and
column sum test on the site and Fourier indices. The factors
$2P_*-1$ and $(1+s_X)^{-1}$ have that bound. For the inverse,
the corresponding weighted absolute row and column sums of
$s_X$ tend uniformly to zero: the two symbols have exponential
coefficient envelopes by crossing (3), while the coefficient
sup of their difference tends to zero by §2. Split at a large
fixed height then use the summable tail, and apply the Neumann
series in this submultiplicative norm. This proves the claim
and the same weighted sup bound $O(1)$ on individual entries.

Use $c_i=\beta^\kappa(1+h_i)^{-6} t_i$ and
$\mu_i=2(1+h_i)$. This gives the first two bounds of (8)
since $\beta^{-2\kappa} A/\beta\le H_1$. There are at most
$C A(1+h)^3$ entries per height in each list. The same count
at a fixed site omits $A$, giving absolute row and column
sums $C\beta^\kappa$ for the extension. Compress to $E_+$
where necessary and keep the fixed unitary factors as in (3).
This proves (9) for this list. The polynomial coefficient tails
give norm convergence on truncation.

For $L_X$ take the components of $\beta^{-1/2}(a_X-a_*)$
as $\beta^{0.04} t_i$ with $\mu_i=2$. There are at most $C A L$
positions. The sum of weighted squares is at most
$C\beta^{-0.08} A L^2/\beta\le C H_1$ by coordinate (1).
Each coordinate is small by the class condition and (6) of
the coordinate proof gives the second bound in (9) for large
$\beta$. Both last sums of (8) follow from the counts by
increasing $C_4$. The use of these enlarged radii in an inverse
requires the order of factors in the next calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
