# What the terminal trace retains

Work at real fitted parameters under the finite transition
assumptions in [README](README.md). No comparison expansion is
used in this file. The weights are the original positive ones.

## 1. Two separate readings

Write $\mathfrak j u=-J_{\rm spin}\bar u$. On the support of
the odd law let $2r$ denote the nullity of $D$. At $r=1$ let
$u$ be any paired unit on the kernel, in chirality $\sigma_0$.
At $r>1$ expressions with $c_1 u$ below are defined as zero.
In the centered variables of A/words,
$X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$,
$X_i\Omega_+=0$. Use the ordered test
$L_\sigma(f)=\sigma(fX)(\bar f J_{\rm spin}X)$ for a unit
chiral row. Its reading after a real spin-blind substitution
$R$ is
$$
 c_1\,\mathbf1_{r=1,\sigma=\sigma_0}
       (|fRu|^2+|fR\mathfrak j u|^2).
$$
The two pulled-back rows restrict to paired rows with
determinant the sum of the two squares. The unmatched
line has source sign $+$ on plus spin and $-$ on minus spin.
Higher nullity needs more insertions. This is Odd/cofactor
(1)–(3). Thus the complete trace, summing over the first
row of every spin pair in both chiralities, is exactly
$c_1\|Ru\|^2$ at nullity two. For $R=1$ it gives the
zero-source mass derivative at the input.

Let $S_j$ be the smooth column of A/stationary 50–58 with
A/integrand 35–58, and set
$$
 \begin{split}
 A_j&=\sqrt L\, S_j,\qquad K_{s:J}=A_s\cdots A_{J-1},\\
 W_{s:J}&=\sum_{j=s}^{J-1}\zeta_j,\qquad
 R_{s:J}=L^{-(J-s)/2}e^{W_{s:J}/2}K_{s:J},\\
 F_s z_1&:=L^{J-s}e^{-W_{s:J}}T_s
        =\int c_1\,\mathbf E_{\rm hist}\|K_{s:J}u\|^2\,d\mu_B .
 \end{split}                                                       \tag{1}
$$
Here $T_s$ integrates the complete terminal trace of the
unmarked ket, without compensation. Only form $F_s$ when
$z_1>0$. The right side is defined in all cases. At the input
$T_J=z_1$. This order of expectation uses the normalized
chronological kernels with all shared choices. It follows
from linearity of centered substitution at each held output.
It does not assert a pure state for an integrated ket.

A row of $A_j$ is $L^2$ times a mean over offsets and paths.
The offsets are the sum of four independent uniform centered
$L$-boxes in four dimensions. A coordinate path is averaged over
the 24 orders. Include the four spin signs and the compatible
adjoint transports. These averaging labels represent a
**linear operator at fixed history**. Each fine site has total
probability $L^{-4}$ over all roots by residue uniformity.
Thus $A_j$ is contractive by variance positivity. For the
composition $A_j A_{j+1}$ take the product of the path labels
at each indicated pair of roots. At fixed history, with $w$
the resulting transported sample of an input $\psi$ and
$\bar w_y$ its mean at output root $y$,
$$
 \|\psi\|^2-\|A_j A_{j+1}\psi\|^2
      =L^8\sum_y\mathbf E_{\rm path}\|w-\bar w_y\|^2 .              \tag{2}
$$
Summing the second moments uses the residue identity twice.
Repeated images and shared links require no independence
of the transports.

## 2. An internal edge survives both repairs

Write $L=2m+1\ge3$, $C_0=[-m,m]^4\cap\mathbb Z^4$ and
$p=(23/48)^4$. The probability of each $r\in C_0$ is at least
$p/L^4$. In one coordinate convolution preserves symmetry
and unimodality, since differencing a moving sum compares
its entering and leaving terms. At displacement $m$ the
count is $\binom{3m+3}3-4\binom{m+2}3$ by bounded compositions.
Multiplying by 48 and subtracting $23L^3$ gives
$60m^2+62m+25$. Use independence across axes.

Freeze a finer history through level $j+2$, including the
input $\psi$. Draw the two transitions in order. For the proof
one can expose the independent raw forest labels of both
substitutions and the first predictor choices before drawing
the middle bonds $U$ at level $j+1$. Use unsliced integration,
N (118.11), A/repair 174–205 and A/integrand 35–44. These
forest labels carry no likelihood from a gauge slice. On a
lifted centered cell the internal replica links are all one.
In the **raw** tree gauge a fine link is clipped relative to
its replica and the gauge is undone. Two facts follow.

* For each middle site $q$ take any inner offset $r\in C_0$
  and order $\rho$. The coordinate path from $Lq$ to $Lq+r$
  stays in that finer cell. Its compatible transport applied
  to $\psi(Lq+r)$ gives a vector $v_{q r \rho}$ determined by
  the frozen data. All its links, including clipped off-tree
  ones, use only the raw finer array and the finer cell tree.
  No repaired middle data are read. In particular
  $\|v_{q r \rho}\|=\|\psi(Lq+r)\|$.
* In a middle cell $Ly+C_0$ take any edge $e=(q,q')$ of the
  outer raw tree. In tree gauge this link and its replica
  are both one. After undoing the gauge the compatible link
  is exactly **raw** $U_e$, regardless of the next output,
  tags or hard repairs. For any order $\pi$ ending with its
  axis, the two paths to $q,q'$ have a common prefix up to
  the nearer endpoint, followed on the longer path by just
  this edge. Their other coordinates agree, and two
  consecutive integers go in the same direction from zero
  unless one is zero. The prefix may involve other clipped
  links depending on all the middle data. It is the same
  isometry on both paths.

Use identical inner offset and order at both ends. Thus for
the two outer samples, with the edge oriented from the nearer
to the farther endpoint,
$$
   \|w_q-w_{q'}\|^2
       =\|v_{q r \rho}-\epsilon_e\,{\rm Ad}(U_e)v_{q' r \rho}\|^2 .
                                                                    \tag{3}
$$
The signs on a seam telescope on the prefix and leave the
actual edge spin sign $\epsilon_e$. The centered cover and
root trivializations are those of Odd/charts 70–123.
A central change of lifts disappears in the adjoint.
The argument never replaces a crossing by an internal link.

In (2) restrict outer and inner offsets to their respective
centered cells. At each fixed $\pi,r,\rho,y$ sum (3) only
over tree edges parallel to the last axis of $\pi$. A vertex
meets at most two. The sum of squared differences is at most
four times $\sum_{q\in Ly+C_0}\|w_q-\bar w_y\|^2$ by the
triangle square inequality. Each edge has six eligible
orders out of 24. The two offset probabilities pay
$p^2/L^8$. Writing $\mathcal E_y$ for this whole tree gives
$$
 \|\psi\|^2-\|A_j A_{j+1}\psi\|^2
 \ \ge\ \frac{p^2}{16}
     \sum_y\sum_{e\in\mathcal E_y}\sum_{r\in C_0}
       \mathbf E_\rho
       \|v_{q r \rho}-\epsilon_e\,{\rm Ad}(U_e)v_{q' r \rho}\|^2 .
                                                                    \tag{4}
$$
This is pointwise for every value of the next output. There
is no averaging of two independent transport histories.
In particular it would be incorrect to freeze the entire
intermediate vector $A_{j+1}\psi$ before averaging $U$.

## 3. Averaging a single real adjoint edge

In N (118.11), $t=\alpha\beta^A_{j+2}$ uses the **fine**
running inverse coupling, and $\alpha>0$ denotes the block
stiffness. Conditional on the first shared predictor choices
each middle edge has the law $U_e=gQ_e$, with
$dP_t(g)\propto e^{t x}dg$ for $g=(x,\mathbf b)\in S^3$ in
unit quaternion coordinates. For a reverse edge use the
inverse of that outcome. The mean adjoint of $g$ is $\lambda I$
on color by conjugation invariance and irreducibility, with
$\lambda=(4c-1)/3$, $c=\mathbf E_t x^2$, by its trace.
The tilt gives $c\ge1/4$, since the symmetrized weight
$\cosh(tx)$ increases in $|x|$ and the untilted moment is
$1/4$. Equivalently integrate
$(x^2-1/4)(\cosh(tx)-\cosh(t/2))\ge0$ under Haar.

The Haar $x$ density is proportional to $\sqrt{1-x^2}$.
Integrating the derivative of
$(1-x^2)^{3/2}e^{tx}$ gives $t(1-c)=3\mathbf E_t x$.
Pairing $\pm x$ gives $\mathbf E_t x=\mathbf E_t[|x|
\tanh(t|x|)]\ge tc/(1+t)$ by $e^{2v}\ge1+2v$ for $v\ge0$.
Therefore $(1+t)(1-c)\ge3c$ for $t>0$, also true at zero.
It follows that
$$
  0\le\lambda,\qquad 1-\lambda\ge\frac4{4+t},\qquad
  \mathbf E_t\|v-\epsilon_e{\rm Ad}(U_e)v'\|^2
     \ge\frac4{4+t}(\|v\|^2+\|v'\|^2) .                            \tag{5}
$$
The last difference of squares before the inequality equals
$(1-\lambda)(\|v\|^2+\|v'\|^2)+
\lambda\|v-\epsilon_e{\rm Ad}(Q_e)v'\|^2$ in expectation.
It holds for complex spinors too. The loss $1-\lambda$ is
also $\le4/t$ for $t>0$ by the integration identity.
This sharp order concerns one edge with aligned inputs only.

Apply (5) to (4) **after** integrating away every future
transition, with unit mass conditional on the middle history.
Do not condition on any coarse held value or assigned mask.
Every middle vertex occurs at least once on its cell tree
and the inner cells partition the entire finer array. Hence
$$
  \mathbf E\big[\|A_j A_{j+1}\psi\|^2\mid
                    \text{history through }j+2\big]
  \le\left(1-\frac{\delta}{4+\alpha\beta^A_{j+2}}\right)\|\psi\|^2,
  \qquad \delta=\frac{(23/48)^8}{4}.                               \tag{6}
$$
The actual predictor probabilities sum to one and (5) has
no dependence on their values. Shared site choices cause
no change. All fields, tags and orders unused in a lower
bound have been retained in the left side.

## 4. At the odd stop

Let $x_k=x+\ell k$, $\ell=11\log L/(3\pi^2)$ and
$k_0'=s+2+((J-s)\bmod 2)$. With $z_1>0$, apply (6)
successively to the actual incoming vectors in (1).
An unpaired last step is contractive. With the A upper
band $\beta_k^A\le 2x_k$,
$$
 0\le F_s\le
 P_{s:J}:=\prod_{k\in\{k_0',k_0'+2,\ldots,J\}}
       \left(1-\frac{\delta}{4+\alpha\beta^A_k}\right)
 \le \left(\frac{4+2\alpha x_{k_0'}}{4+2\alpha x_{J+2}}\right)^\gamma ,
 \qquad \gamma=\frac{\delta}{4\alpha\ell}>0 .                      \tag{7}
$$
For the last inequality sum the lower integrals of the
decreasing reciprocal over $[k,k+2]$, with factor $1/2$.
An empty product has $k_0'=J+2$. Without the band the
product bound still holds. Equivalently for **all** data
in this real domain, even without assuming positivity of
the denominator,
$$
  e^{-u_0^A} z_1\ \ge\
    L^{J-s}e^{-W_{s:J}} P_{s:J}^{-1} e^{-u_0^A} T_s .               \tag{8}
$$
At fixed $x,L,s=s_*$ the rescaled fraction vanishes at
least as fast as $O((1+J)^{-\gamma})$ uniformly over sides,
odd labels and targets satisfying the band. A positive
constant lower bound on this fraction is incompatible
with the actual normalized kernels, even if unmarked
comparison is perfect. Equation (8) goes in the useful
direction for bounding a normalized source. It requires
a lower estimate for the compensated **terminal** trace
before it can give a quantitative denominator.

For example the normalized source pair of the rescaled
auxiliary column is $Q_s C^{-1}$, where
$$
 Q_s=z_1^{-1}\int c_1\,\mathbf E_{\rm hist}
       K_{s:J}\Pi_{\ker D}K_{s:J}^\dagger\,d\mu_B .
$$
It is positive in the $Q_s$ convention,
$\operatorname{Tr}Q_s=2F_s$ and $\|Q_s\|\le F_s$,
since each pair of columns is orthogonal with equal norm.
The signed skew block has trace norm $2F_s$. For history
dependent rows of norm at most one at levels $s,t$, the
corresponding cross reading is bounded by $\sqrt{F_sF_t}$
by Cauchy–Schwarz on the same law. This statement is about
transported auxiliary tests. For the original physical
sources use [restoration](physical.md) instead.
