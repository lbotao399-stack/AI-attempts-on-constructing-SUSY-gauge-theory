# What the scalar vacuum information can distinguish

These two finite examples test improvements based only on the circle algebra, orientation, equality of integrated coordinate energies and the small increase of one vacuum. They satisfy those properties. They do not implement the Wilson link map, the gauge measure or the physical renormalization map.

## A four-dimensional block

Let $H=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $J=H\otimes I_2$, $C=\operatorname{diag}(H,-H)$ and $G=\operatorname{diag}(I_2,-I_2)$. Choose $z\ge0$ and a fair sign $\sigma$. On one quartet put

$$
D=\frac{I+\sigma zJ}{1+z^2},\quad
c=(1+z^2)^{-1/2},\quad
D_m=mI+(1-m)D,\quad h_m=1+m^2z^2 .
$$

Since $J^2=-I$, $J^T=-J$ and $J$ anticommutes with $G$ and $C$, we have $GDG=D^T$, $D^T C=CD$, and $D+D^T=2D^TD=2c^2 I$. Direct multiplication gives

$$
\frac{\operatorname{Pf}(CD_m)}{\operatorname{Pf}(C)}
=\frac{h_m}{1+z^2},\qquad
K_m=D_m^{-1}(I-D)=\frac{mz^2 I-\sigma zJ}{h_m},
\qquad K_mK_m^T=\frac{z^2}{h_m}I .
$$

Use $3n^4$ blocks, $n\ge2$. A fixed pair of projected coordinates in positions 1 and 3 of the first block, with the second row paired as in the main theorem, has absolute centered entry $z/h_m$. Reading the sign recovers its absolute value. The unweighted reading of that entry vanishes by sign symmetry. Every height is strictly positive. Degenerate heights are grouped into whole projections.

Write $\gamma\in(0,1/4]$ and $y=\gamma/n^2$. The elementary inequality $(1+u)^b\le(1-bu)^{-1}$ for $u\ge0$, $bu<1$ follows by bounding the binomial coefficients by $b^j$ and summing the geometric series.

## The linear term in the window

Pick exactly $3n^2$ active quartets uniformly among the blocks, with $z=n$ on them and $z=0$ elsewhere. The vacuum is constant across configurations at each mass. Every integrated coordinate energy is identical by symmetry. At the outer probe

$$
Z_y/Z_0=(1+\gamma^2/n^2)^{3n^2}\le(1-3\gamma^2)^{-1}\le1+4\gamma^2.
$$

At zero mass use a sign test supported at $d=(1+n^2)^{-1/2}$. The first block is active with probability $1/n^2$, so the absolute reading is $1/n\ge d$. Here $y/d\to0$ and $n^4 y^2=\gamma^2$. This excludes a universal quadratic window estimate in place of the linear bound with a constant times the same vacuum budget divided by $n^4 y^2$. In particular one cannot discard the restriction on the record in the adjacent-pair quadratic theorem by these algebraic estimates alone.

## Rare records and the order of the mass change

With probability $\gamma^2$ under the **massless vacuum law** take all $b=3n^4$ quartets active with $z=1/(2\gamma)$. Otherwise use $z=0$ throughout. Realize this with a single underlying positive probability by weighting the two types in proportion to their stated probabilities divided by their strictly positive zero-mass Pfaffians. Split the signs symmetrically within each type. All probe masses use this very same underlying law. Coordinate energies again agree after integration.

The outer ratio is $1+\gamma^2[(1+1/(4n^4))^b-1]\le1+3\gamma^2$. At $t=y/2$, write $h=1+1/(16n^4)$. Reading the sign on the rare type gives a common-divisor change of

$$
\frac{\gamma}{2}(h^{b-1}-1)\ \ge\ \frac{\gamma}{16}
$$

by Bernoulli's inequality and $b-1\ge2n^4$. The upper bound in the paper with $e=3\gamma^2$ is $3\gamma/2$. With separate divisors the same change is

$$
\frac{\gamma}{2}
\left(\frac{h^{b-1}}{1+\gamma^2(h^b-1)}-1\right)
\ \ge\ \frac{\gamma}{32},
$$

since $h^{b-1}\ge9/8$ and $h^b\le16/13$. Thus a bound of order $e$ with an absolute constant would fail even under exact coordinate isotropy. The limits $\gamma\downarrow0$ and $n\to\infty$ may be coupled arbitrarily.

The [rational check](examples.py) verifies the block identities and the bounds at 60 parameter pairs. The general estimates above are written proofs. They leave room for improvements that use further structure of the actual interacting law.
