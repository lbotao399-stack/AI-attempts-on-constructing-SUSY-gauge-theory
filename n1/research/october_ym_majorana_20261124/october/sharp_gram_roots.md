# Gram estimates on the common Wilson family

Fix a simple compact matrix gauge group $G$, a kernel penalty $b>0$, and an incoming mesh and period order $f$. The construction chooses one Wilson family $C$, one refinement $f.\mathrm{refine}(g)$, one mixed table $S$, and a final witness $F$ on these data. The same choice supplies its full-mesh limit at the refined periods, its local insertion estimates, its logarithmic transfer bounds, every character realization and the OPE prescription. [Funding and extraction](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Assembly/Flowers.lean#L69-L87) · [Original joint statement](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Measured.lean#L11-L36)

## The inlet through weight three

Let $x$ be the original raw label of degree $d\le3$, $H=C.\mathrm{labels}.\mathrm{level}(d)$ its frame and $a_k=C.S.a(k)$ the lattice spacing. Simplicity puts every nonunit frame vector in weight at least four. Thus $H.\mathrm{core}(x)=0$, and the core-coordinate splitting reads $x=x(0)e_0$. At $r=C.\mathrm{ref}(d)$ the reference unit is $a_r^d e_0$. Consequently the **same raw $x$** at every cutoff satisfies

$$
 x=\frac{x(0)}{a_r^d}C.\mathrm{refUnit}(d),\qquad
 \mathrm{quota}(C,d,k,N,p,x)=\frac{|x(0)|}{a_r^d}a_k^d
 \quad(r\le k\le N).
$$

The first identity holds before projection to the field quotient. The second uses linear cutoff calibration and propagation of the physical unit down to level $k$. For every filter $\phi$ finer than $f.\mathrm{fuse}$, sufficiently large $k$ have $a_k\le1$ and $\widehat\beta_k\ge |x(0)|/a_r^d$. For each such $k$, $N\ge k$ eventually in $\phi$. Hence the inlet exponent is one, with constant approximating family $q(N,p)=x$ and quotient value $S.\mathrm{project}(d,x)$. For $1\le d\le3$ the displayed exact formula even tends to zero with $k$, so exponent zero suffices. [Frame gap](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Prices/FirstFloor.lean#L23-L46) · [Raw scalar splitting](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extra/SOURCE_HISTORIES/Sizes.lean#L84-L96) · [Physical-unit quota](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Clauses.lean#L27-L51)

## The outlet through weight three

For arbitrary $d$, let $L:S.\mathrm{Field}(d)\to\mathbb C$ be complex linear, $w\le d$, $w\le3$. Assume $L$ vanishes on all fields included from degrees $e<w$. Composing $L$ with the quotient map gives the continuous linear map $M=L\circ S.\mathrm{project}(d)$ on raw coordinates. If $w>0$, inclusion of the degree-zero scalar gives $L(S.\mathrm{unit}(d))=0$. Since $a_r^d>0$, $M(e_0)=0$, so $M(x)=M(H.\mathrm{core}(x))$. The original reference-norm bounds yield

$$
 \begin{aligned}
 w=0:\quad |M(x)|&\le\|M\|(a_r/a_k)^d\,\mathrm{quota}(C,d,k,N,p,x),\\
 w>0:\quad |M(x)|&\le\|M\|(a_r/a_k)^{d\mathbin{\dot-}3}\,
                         \mathrm{coreQuota}(C,d,k,N,p,x).
 \end{aligned}
$$

Here $d\mathbin{\dot-}3=\max(d-3,0)$ is subtraction in the source's natural-number exponent. The core quota is bounded by the full quota. Take any nontrivial subfilter $u\le\phi$, any raw family $q\to x$ in $u$, and any eventual upper bound $z$ on its quota at level $k$. Nontriviality gives $z\ge0$. Continuity and the finite bounds give $|M(x)|\le\|M\|(a_r/a_k)^j z$, where $j=d$ for $w=0$ and $j=d\mathbin{\dot-}3$ otherwise. For large $k$, $a_k\le1$, $j\le d-w$, and $\widehat\beta_k\ge\|M\|a_r^j$. Hence

$$
 |L(S.\mathrm{project}(d,x))|\le
      \widehat\beta_k\,a_k^{-(d-w)} z .
$$

The level threshold precedes the choice of the nontrivial subfilter and $q,x,z$. [Reference and core estimates](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Prices/FirstFloor.lean#L72-L115) · [Filter and annihilation clauses](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Clauses.lean#L17-L30)

## The Gram form and its domain

Take any ultrafilter $u$ finer than the refined order's fused filter, any finite degree horizon $D$, and any admissible portfolio $X$ from the density estimates. Such portfolios exist on that very $u$. Graded tuning gives complex linear isomorphisms $Y_{k,d}$ from the free field quotient of degree $d$ to the physical field quotient, jointly compatible with the specified filtration through $D$. For $d\le D$ the actual real bilinear form pulled back in **both** arguments by $Y_{k,d}$ converges in operator norm to the free model form $B_d$ on the underlying real free field space. The enlarged free comparison on raw labels is instead the pullback of $B_d$ by the quotient map. [Portfolio existence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Reading.lean#L50-L67) · [Tuning and real pullback](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Compatible.lean#L138-L180) · [Two operator domains](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Pairing.lean#L56-L76)

Write $B_{k,d}$ for this form in its fitted free coordinates. Free positivity and finite-dimensional compactness supply $\delta_d>0$ with $B_d(v,v)\ge\delta_d\|v\|^2$. Eventual operator-norm error at most $\delta_d/2$ gives

$$
 B_{k,d}(v,v)\ge\frac{\delta_d}{2}\|v\|^2,\qquad
 \|B_{k,d}\|\le\|B_d\|+\frac{\delta_d}{2}.
$$

The upper estimate in the entry theorem provides, for each physical $x$, lifts with quota at most $\widehat\beta_k^p a_k^d\|Y_{k,d}^{-1}x\|$. The lower estimate in the departure theorem gives $\|Y_{k,d}^{-1}S.\mathrm{project}(d,x)\|\le K a_k^{-d}z$ on every nontrivial subfilter. Here $K=2\sqrt{(1+\|\mathrm{modelFull}(C,d)\|)/(\delta_d/2)}$ uses the norm of the enlarged form on raw labels. These estimates bound each of the finitely prescribed degrees on the chosen horizon. [Coercivity perturbation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Matrix/Stability.lean#L53-L69) · [Entry estimate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Access.lean#L110-L119) · [Departure on subfilters](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SharpGram/Weak/Access.lean#L135-L158)
