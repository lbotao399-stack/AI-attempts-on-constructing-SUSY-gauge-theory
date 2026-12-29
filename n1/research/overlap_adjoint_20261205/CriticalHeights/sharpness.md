# Two cancelling heights

The following finite quaternionic examples test the implications of
the row bounds in [Values §§1 and 3](values.md). They satisfy the
overlap circle and charge identities. They do not realize the lattice
Wilson action, product Haar law, the full analytic expansion in the
mass or the physical renormalization group. We use the same normalization
of the centered and raw entries as [Source (1)–(3)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).

## 1. The block and the signs

In the paired Weyl frame let $J_{12}=1$, $J_{21}=-1$ with zero
diagonal on the two spin coordinates. With $1$ denoting the two by
two identity in block entries, take

$$
 C=\begin{pmatrix}-J&0\\0&J\end{pmatrix},
 \quad Q=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \quad D(t)=\frac{t^2+tQ}{1+t^2},\qquad t>0 .
$$

Since $Q^*=-Q$, $Q^2=-1$ and $CQ=-QC$,

$$
 \begin{aligned}
  D(t)^T C&=CD(t),&
  D(t)^*D(t)&=\operatorname{Re}D(t)=\frac{t^2}{1+t^2}\,1,\\
  c(t)&=\frac{t}{\sqrt{1+t^2}},&
  d_{c(t)}^2&=\frac{t^2+m^2}{1+t^2},\\
  K_m(t)&=(1-D(t))D_m(t)^{-1}
        =\frac{m-tQ}{m^2+t^2},&
  D_m(t)^{-1}&=1+(1-m)K_m(t).
 \end{aligned}                                                       \tag{1}
$$

Use the direct sum at $t=h,2h$. The vacuum is
$p_m=d_{c(h)}^2d_{c(2h)}^2$ in the orientation $p_1=1$.
The coordinate covectors $e^i$ refer to the displayed four-component
frame. For a positive amplitude $s$ take the ordered rows $u,v$ with

$$
 v=s(e^1,e^1),\qquad
 u=s(e^4,-\lambda e^4),\qquad
 \lambda=\frac{4h^2+m^2}{2(h^2+m^2)} .
$$

Because $C^{-1}(e^4)^T=-(e^3)^T$, the two entries in
$vD_m^{-1}C^{-1}u^T$ are

$$
 (1-m)\frac{s^2h}{h^2+m^2},
 \qquad -(1-m)\frac{2s^2\lambda h}{4h^2+m^2}.
$$

They sum to zero and their absolute sum is
$2(1-m)s^2h/(h^2+m^2)$. This cancellation holds on the
entire opposite block between the two rows and their spin partners.
Every uncut same-chirality centered entry there is bounded by
$5s^2m/h^2$ since $\lambda\le2$. The raw unit costs at most $5s^2$.

Take $r$ orthogonal copies, with separate source positions.
Cross-copy entries vanish, so only the pairing internal to each copy
contributes to this word. There are two distinct heights in total
and $2^r$ assignments. The fully resolved absolute sum is the $r$th
power of the one-pair sum. The uncut word vanishes.

## 2. Why two unrestricted pairs exhaust the second moment

Write $b=a/x$ for the height scale in Values §3. Take $b\le1/2$ and
$0<z\le1/2$, and choose

$$
 s^2=b,\qquad h=bz,\qquad m=bz^4 .
$$

The same construction works with $m=a\rho$ by taking
$z=(x\rho)^{1/4}$. Give this block configuration probability $z^2$,
and the identity $D=1$ with the same rows probability $1-z^2$.
This is a finite positive Pfaffian law. Use preweights

$$
 \frac{z^2/p_m^r}{z^2/p_m^r+1-z^2},\qquad
 \frac{1-z^2}{z^2/p_m^r+1-z^2},
$$

where $p_m$ is the vacuum of one two-height copy. The vacuum of the full direct
sum occurs once. The preweights here may depend on the parameters.

For either row $f$,

$$
 \begin{aligned}
 \|f\|^2&\le5b,\\
 \mathbb E_m\|fD_m^{-1}\|^2
   &\le5b\left(1+z^2\frac{1+h^2}{h^2}\right)\le12/b,\\
 5s^2m/h^2&=5z^2,\qquad
 \frac{2(1-m)s^2h}{h^2+m^2}
    =\frac{2(1-m)}{z(1+z^6)}\ge\frac{1}{2z}.
 \end{aligned}                                                       \tag{2}
$$

Each uncut fixed-degree output on this roster is bounded. On both
heights $\min(1,c/b)\ge z/2$. Even the constant factor $z/2$
on each of $k$ specified weighted lines therefore gives an absolute
expectation on the rare draw at least

$$
             2^{-r-k} z^{2-r+k}.                                   \tag{3}
$$

At $k=r-2$ the right side stays positive as the probability goes to
zero. For $r\ge3$ and $k=r-3$ it diverges. The same argument works
for real total weight exponent $k\ge0$ by taking individual powers
of $z/2$. The threshold is sharp for conclusions based only on the
displayed moment, norm and bounded uncut output assumptions.
For physical weights $\min(1,c/a)$ the bound gains $x^{-k}$.
Below the threshold that additional fixed power cannot offset
$z^{2-r+k}$ when $z=(x\rho)^{1/4}$ on a fixed plateau.

## 3. Why a power loss cannot be dropped from the inputs

Take just the two-height configuration, with probability one.
Let $z\ge2$ grow as $\log x$ and take $s^2=bz^2$, $h=bz$,
$m=a\rho$. Eventually $h<1/2$ and $m\le h$.
Then $\|f\|^2\le5bz^2$ and
$\|fD_m^{-1}\|^2\le5(1+h^2)/b$.
The uncut same-chirality bound is $5m/b=5x\rho$. At each fixed
$\eta>0$, $z^2\le x^\eta$ eventually. Both heights lie between
$a x^{-1-\epsilon}$ and $a x^{-1+\epsilon}$ for every fixed
$\epsilon>0$ eventually, but the absolute sum per pair is at least
$z/2$. We can also use $\eta=1/(4J)$ and $\epsilon=1/J$ by
increasing each onset. Thus even for one pair a bound by every
positive power of $x$ need not be a uniform constant.

[Exact checks](check_exact.py) multiply the exterior polynomial
directly in the eight-coordinate block, check the unit and signs,
and expand the copies for $1\le r\le8$. The inequalities in
(1)–(3) give the argument for all $r$.
