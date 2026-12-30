# A single continuous test across both off-diagonal cells

Use the independent-row model of
[the six-slot example §§1–3](../mass_gap_u08_filtered_exterior_rows_20261229/example.md).
The calculation below distinguishes a Lipschitz condition at
the joint origin from any fixed Hölder exponent strictly below
one. It also gives the rate at scales above the critical one.

## 1. Values before taking the limit

For clarity, take $0<b\le1$, $0<w\le1/2$ and $m=b y$,
$0<y\le w$. Two blocks have half-overlap
$D(\tau)=(\tau^2+\tau Q)/(1+\tau^2)$,
$Q=\left(\begin{smallmatrix}0&I_2\\-I_2&0\end{smallmatrix}\right)$,
at $\tau=bw,2bw$. The third is the unit block. Their true
heights are $c(\tau)=\tau/\sqrt{1+\tau^2}$ and $1$.
Use the charge convention, fixed bare weights $w^2/p_0$
and $1-w^2$, and complementary draw $D=1$ as in that
example. Thus $Z_m=1+5y^2/4+y^4/(4w^2)$ lies in $[1,3]$.
All bare data for each $(b,w)$ are fixed before varying $m$.

Take uncut spectators $u_i=\sqrt b(e_i,e_i,0)$, $1\le i\le4$,
and displayed positions
$f=\sqrt b(e_1,(1+w)e_1,e_1)$,
$g=\sqrt b((1+w)e_4,e_4,e_4)$.
They belong to the eight-row roster with paired partners
in the example. The six rows are independent. Its uniformly
conditioned normalized Gram and complete moment bounds there
give $R^2\le C b$, $\int F\,d\pi_m\le C$ and
$\int O\,d\pi_m\le C y=Cm/b$. One may take $T=B$.

All unit-height entries vanish in the centered covariance.
The **signed mean** two-by-two array on the first two heights,
in order $f,g,u_1,u_2,u_3,u_4$, is

$$
       S\begin{pmatrix}
           -(1+w)&1\\ (1+w)^2&-(1+w)
        \end{pmatrix},\qquad S=\frac{3}{4wZ_m}.                    \tag{1}
$$

Indeed before changing the two endpoint rows the diagonal
entries were $-S$ and both off-diagonal entries were $S$.
The first endpoint scales the second row of the array by
$1+w$, the second endpoint scales its first column by $1+w$.
The unit components of $f,g$ do nothing here. Thus the
uncut mean is $w^2 S\to0$.

## 2. One test function on the scaled arguments

Fix $\gamma>0$ and use
$g_\gamma(c,d)=\min(1,|c-d|/r)^\gamma$ at $r\ge b$.
This is continuous, vanishes on the whole diagonal,
and needs no information about $w$ or the draw.
In particular the actual signed response on the coordinate
of (1) is

$$
     (1+(1+w)^2) S\,
          \min(1,|c(2bw)-c(bw)|/r)^\gamma .
$$

There is no triangle inequality loss on these two cells.
For $0<v\le1/2$, $c(v)\le v$ and $c(2v)\ge4v/3$,
while $c'(v)\le1$. Thus

$$
    \frac{1}{2w}\left(\frac{bw}{3r}\right)^\gamma
        \le \text{response} \le
    \frac{3}{w}\left(\frac{bw}{r}\right)^\gamma .                  \tag{2}
$$

[Border](Border.lean) proves the lower bound and
[Threshold](Threshold.lean) proves continuity, the diagonal
identity and uniform divergence for $0<\gamma<1$ at $r=b$.
The two signed entries, the diagonal entries and their uncut
sum are checked as direct six-by-six Pfaffians in
[check_exact.py](check_exact.py) at rational data.

Take $b=a/x$, $r=b x^\delta$, $w=1/x$ and $y=x\rho$
on the scale of [Transfer](transfer.md). Eventually $y\le w$.
For $\gamma=1$ the test obeys the joint-origin hypothesis
of the statement, and (2) has order $x^{-\delta}$.
For $0<\gamma<1$ and $\delta=0$, (2) grows at least as
a positive constant times $x^{1-\gamma}$. This even violates
a subpower first moment. The physical centered factor
$(1-m)^3$ preserves both conclusions.

This proves sharpness for the indicated **finite inputs**,
including the original choice of bare weights within this
model. It gives neither a Wilson-link counterexample nor a
failure of a continuum bound on the fitted adjoint law.
