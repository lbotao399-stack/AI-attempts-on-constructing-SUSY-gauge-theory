# What controls the physical left–right pair?

[Physical numerators](chiral-weights.md) · [Measured inverses](valence.md) · [Small modes](low-modes.md) · [Closed walks](walk-bound.md) · [Finite checks](check_chiral.py)

Use the two massless gauge laws and the limits of $N,t,g$ in the
[small-mode bound](low-modes.md#the-sharp-and-smooth-laws). For the
sharp law take the actual adjoint Berezin integral on its support.
Its identification with the [flow](occupied.md) requires the
hypotheses stated there.

Take the [contact-subtracted bilinears](chiral-weights.md#distinct-insertions-and-a-bound-with-a-gauge-event)
$B_+(x),B_-(y)$ with the factor two and the subtraction of six. Their
susceptibility is the sum over the second site averaged over the
first. It includes coincidence. If the [index condition](index-four.md)
holds, the one-point functions vanish and the susceptibility is
connected. For the sum [excluding all equal times](time-separation.md)
there is a separate bound. For the full sum, in both laws,

$$
\boxed{
\liminf\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}
 \langle B_+(x)B_-(y)\rangle
\ \ge\
12\int_{[-\pi,\pi]^4}\frac{R(p)-B(p)}{R(p)+B(p)}
                  \frac{d^4p}{(2\pi)^4}
\ >\ \frac{5061}{5000}.}
$$

Here $B(p)=\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)-1$ and
$R(p)^2=B(p)^2+\sum_{\mu\ {\rm axes}}\sin^2 p_\mu$, with $R>0$.
There are two finite bounds. For $N\ge3$ the [trace argument below](#a-bound-at-every-period-from-three-on)
gives $12/97$ in both laws. For $N\ge11$ the [closed walks](walk-bound.md)
give $5061/5000$ with strict inequality when the fine plaquette cap
is at most $1/1000$. Both survive conditioning on any gauge event
of positive vacuum probability.

The bound concerns the **physical massless** insertions. No mass
has been introduced into the vacuum. The matching upper bound
would suffice to control all displacement weights of modulus at
most one at once.

The full lower bound by itself allows concentration on equal times.
After removing all pairs up to a fixed temporal distance $r$,
[the remaining sum](time-tail.md) still has the free tail as a lower
bound. Its coefficient at large $r$ is $3/\pi^2$. This requires no
upper bound on the susceptibility.

## The finite identity and the singular contribution

Use $\mathbb E$ for the massless gauge probability. It gives zero
probability to $\det D=0$ because its density contains the vacuum
Pfaffian. The physical brackets use the **undivided** source
coefficient integrated against the original gauge weight and then
divided by the integrated vacuum. In those brackets a singular field
can contribute.

On the invertible set put $S=D^{-1}-1$ as in [Step 11](main.tex#L222).
Then $S^\dagger=-S$ and $\gamma_5S+S\gamma_5=0$. Let
$P_\pm=(1\pm\gamma_5)/2$. At a fixed invertible field the
[opposite-chirality formula](chiral-weights.md#two-opposite-chiralities)
gives the ratio of the two-point numerator to the vacuum as

$$
 2\|P_+ S(x,y)P_-\|_{\rm HS}^2,\qquad
 \|A\|_{\rm HS}^2=\operatorname{Tr}A^\dagger A .
$$

Indeed each two by two block for a pair of colors has two rows of
equal squared norm. The numerator is four times the square of the
first row. Summing over sites gives twice the squared norm of the
whole upper off-diagonal block. The lower block is minus its adjoint,
so this equals $\operatorname{Tr} S^\dagger S$. In particular,

$$
\begin{aligned}
\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}\langle B_+(x)B_-(y)\rangle
={}&\frac1{N^4}\mathbb E\operatorname{Tr} S^\dagger S\\
&+\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}
   \langle\mathbf1_{\det D=0} B_+(x)B_-(y)\rangle .
\end{aligned}
$$

The second line is nonnegative by the
[sign of the undivided coefficient](chiral-weights.md#one-sign-for-every-subset-of-pairs).
Only index zero can enter that line. Both terms are finite at fixed
cutoff by the bounded numerator and positive integrated vacuum. We
make no assumption about the Haar measure of the singular set.

An alternative formula uses two independent scalar source variables
$m_+,m_-$. In the [mass polynomial](chiral-weights.md#the-mass-polynomial)
take $m_+$ on the left pairs and $m_-$ on the right pairs. Write
$Z_{m_+,m_-}(1)$ for its integral against the gauge weight, with
the same unit-mass orientation as $Z_0(1)$. Picking one pair of
each chirality gives, also on the singular set,

$$
\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}\langle B_+(x)B_-(y)\rangle
=\frac4{N^4Z_0(1)}
  \left.\frac{\partial^2 Z_{m_+,m_-}(1)}
                 {\partial m_+\,\partial m_-}\right|_{m_+=m_-=0}.
$$

A second derivative in a single common mass would also include
two left or two right pairs. Those terms can have index $4$ or $-4$.

## A bound at every period from three on

With $d=12N^4$ components and $N\ge3$, the signed two-link shifts
$T_i$ from the [Wilson square](regulator.md#3-the-lower-bound-without-a-square-root-loss)
satisfy $\operatorname{Tr}T_i^2=0$. Two hops in one direction
move a matter site by two, so there is no diagonal entry.
The four gamma matrices have zero mixed trace. Consequently

$$
\begin{aligned}
\|\gamma_5H_W-(\gamma_5H_W)^\dagger\|_{\rm HS}^2
&=\sum_{i\ {\rm axes}}\|T_i-T_i^\dagger\|_{\rm HS}^2
=4\cdot2d=8d.
\end{aligned}
$$

The polar identity is $\gamma_5H_W=(2D-1)|H_W|$.
For a sharper norm estimate write

$$
\gamma_5H_W=3-
\sum_{i\ {\rm axes}}\left(
 \tfrac{1-\gamma_i}{2}T_i+
 \tfrac{1+\gamma_i}{2}T_i^\dagger\right).
$$

The two spin projections on each axis are orthogonal and complementary.
Each parenthesis is unitary, hence $\|H_W\|\le3+4=7$.
Subtracting $|H_W|$ from $\gamma_5H_W$ leaves its skew part
unchanged. By $D+D^\dagger=2D^\dagger D$,

$$
\begin{aligned}
8d &\le 4\|2(D-1)|H_W|\|_{\rm HS}^2
\le16\cdot49\big(d-\operatorname{Tr}D^\dagger D\big),\\
\operatorname{Tr}D^\dagger D &\le \frac{97}{98}d .
\end{aligned}
$$

When $D$ is invertible, expand the square

$$
\begin{aligned}
0&\le\|D^{-1}-\tfrac{98}{97}D^\dagger\|_{\rm HS}^2\\
&=\operatorname{Tr}(D^\dagger D)^{-1}-2\frac{98}{97}d
  +\left(\frac{98}{97}\right)^2\operatorname{Tr}D^\dagger D
\le\operatorname{Tr}S^\dagger S-\frac{d}{97}.
\end{aligned}
$$

Multiply by the vacuum. At a singular field the right side of the
desired pair bound is zero and the undivided pair is nonnegative.
For either weight this proves

$$
\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}\langle B_+(x)B_-(y)\rangle
\ge \frac{12}{97}.
$$

Lean checks the [spin trace](../formal/overlay/Paper/PairTrace.lean),
[absence of a two-hop return](../formal/overlay/Paper/HoppingTrace.lean),
[split into singular and regular fields](../formal/overlay/Paper/PairGauge.lean)
and [integrated bounds](../formal/overlay/Paper/Susceptibility.lean).
The length-ten argument uses additional written estimates.

## A lower bound without interchanging the limits

Choose $0<m<1$ with $m\to0$ and $b/m\to0$ for the
[error $b$](valence.md) of the corresponding cutoff. This mass enters
only the measurement $D_m=m+(1-m)D$. Since $D^{-1}=1+S$,

$$
 1+S^\dagger S=(D^\dagger D)^{-1},\qquad
 D_m=(1+mS)D .
$$

For each eigenvalue $q\ge0$ of $S^\dagger S$, the inverse squared
singular value of $D_m$ is $(1+q)/(1+m^2q)$. Thus

$$
\begin{aligned}
\frac1{N^4}\mathbb E\operatorname{Tr} S^\dagger S
&\ge\frac1{N^4}\mathbb E
 \sum_{q\ {\rm eigenvalues}}\frac{q}{1+m^2q}\\
&=\frac{12}{1-m^2}
 \left(\frac{\mathbb E\operatorname{Tr}(D_m^\dagger D_m)^{-1}}{12N^4}-1\right).
\end{aligned}
$$

The [common trace limit](valence.md#the-common-trace-limit) proves the
first inequality in the box. Apply the [two squares](walk-bound.md)
to the free momentum matrices away from the single zero at $p=0$.
On integrating, the middle term in the box is at least

$$
\frac{12}{800^2}\left(1600\cdot\frac{135}{2}-\frac{858867}{16}\right)
=\frac{2607399}{2560000}>\frac{5061}{5000}.
$$

## One upper bound would decide all displacements

Take the representatives $-N/2\le z_i<N/2$ and extend the finite
correlation by zero outside this box. Let $K(z)$ be the
[free spin matrix](valence.md#a-matrix-element-at-fixed-lattice-displacement).
The following two statements are equivalent for either law.

1. The upper limit of the susceptibility is at most the integral
   in the box, including its factor twelve.
2. The massless correlations satisfy

$$
\sum_{z\in\mathbb Z^4\ {\rm displacements}}
\left|\frac1{N^4}\sum_{x\ {\rm matter\ sites}}
 \langle B_+(x)B_-(x+z)\rangle
 -6\|P_+K(z)P_-\|_{\rm HS}^2\right|\longrightarrow0 .
$$

For the forward implication subtract the massive lower bound from
the susceptibility. The difference consists of two nonnegative terms,
the integrated singular contribution above and

$$
\frac1{N^4}\mathbb E\sum_{q\ {\rm eigenvalues}}
  \frac{m^2 q^2}{1+m^2 q} .
$$

Both must tend to zero. Now

$$
\begin{aligned}
D_m^{-1}
 &=(1+S)(1-mS)(1+m^2 S^\dagger S)^{-1},\\
\frac{P_+D_m^{-1}P_-}{1-m}
 &=P_+S(1+m^2 S^\dagger S)^{-1}P_- .
\end{aligned}
$$

The off-diagonal part has again the two blocks related by minus
adjunction. Consequently

$$
\begin{aligned}
&\frac2{N^4}\mathbb E
 \left\|P_+\left(S-\frac{D_m^{-1}}{1-m}\right)P_-\right\|_{\rm HS}^2\\
&=\frac1{N^4}\mathbb E\sum_{q\ {\rm eigenvalues}}
 q\left(\frac{m^2q}{1+m^2q}\right)^2
 \le\frac1{N^4}\mathbb E\sum_{q\ {\rm eigenvalues}}
 \frac{m^2q^2}{1+m^2q}.
\end{aligned}
$$

The right side tends to zero. The same holds after multiplying each
site block on the right by its unitary transport. These transports
commute with the spin projections. By the
[summed mean-square limit](valence.md#all-displacements-at-once)
and $1/(1-m)\to1$, the transported upper block of $S$ therefore
converges in the same norm to $P_+K(z)P_-\otimes1_3$.

For each block use

$$
\left|\|A\|_{\rm HS}^2-\|B\|_{\rm HS}^2\right|
\le\|A-B\|_{\rm HS}(\|A\|_{\rm HS}+\|B\|_{\rm HS}) .
$$

Sum and apply Cauchy over sites, displacements and the gauge
probability. The first factor tends to zero and the second stays
bounded. The factor two in the physical pair times the three colors
gives the six in statement 2. Its remaining singular term is
nonnegative at every displacement and has sum tending to zero.

Conversely the sum of the free squares in statement 2 equals
the integral in the box. To see this, the constant part of the
free inverse drops out, and the Clifford relations give

$$
 \left\|P_+\left(\sum_{\mu\ {\rm axes}}\gamma^\mu\sin p_\mu\right)
 P_-\right\|_{\rm HS}^2=2\sum_{\mu\ {\rm axes}}\sin^2p_\mu .
$$

Apply the same Fourier identity as for the full inverse and divide
by $(R+B)^2$. Summing statement 2 now proves statement 1.

The sum of absolute differences bounds the error after multiplication
by any displacement weights of modulus at most one. In particular
it bounds all Fourier errors uniformly. At $z=e_i$ the predicted
physical value is $12c^2$ with [the one-step coefficient $c$](valence.md#a-nonzero-test-with-opposite-chiralities).
These conclusions for the physical pair require the open upper
bound. The lower bound alone does not give them.

## Why the mass cannot simply be set to zero

For each $N$, keep the flat transverse holonomies of the
[zero-mode example](flat-modes.md) in three directions. In the fourth
multiply the transverse rotations by an angle $\theta$ at every
matter step, with opposite signs on the two complex color lines.
Commuting diagonal fine lifts keep every plaquette equal to one.
The transverse momenta are periodic with fourth component shifted
by $\pm\theta$. The third color remains antiperiodic. For
$0<\theta<2\pi/N$ there are no zero modes. On the eight transverse
spin and color states with unshifted momentum zero one has

$$
B=-\cos\theta,\qquad R=1,\qquad
D^\dagger D=\sin^2(\theta/2),\qquad q=\cot^2(\theta/2).
$$

At $N\ge2$ and $\theta=N^{-3}$ the contribution of these states to
$N^{-4}\operatorname{Tr}S^\dagger S$ is at least $8N^2$,
since $\cos(\theta/2)\ge1/2$ and $\sin(\theta/2)\le\theta/2$.
Their contribution to the massive lower bound at $m=N^{-1}$
is at most $8/N^2$. Thus even zero curvature permits an arbitrarily
large difference at a fixed background. This example gives no lower
bound on its probability under the massless gauge law. The missing
estimate is after gauge integration. Neither statement concerns the
renormalized limit at fixed physical distance in Step 14.

[Exact exterior products](check_chiral.py) check the mixed derivative
and the trace error on rational examples. For the diagonal matrix
$D=\operatorname{diag}(0,1,0,1,0,1,0,1)$ in spin-major order with
two colors, the mass polynomial is $m_+m_-$ and the two-point
numerator is four despite zero vacuum. This is an algebraic example.
No gauge-field realization of that matrix is assumed.
