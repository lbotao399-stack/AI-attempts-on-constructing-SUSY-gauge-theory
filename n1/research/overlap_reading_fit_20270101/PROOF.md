# Lower readings and the coefficient map

The question in [Charge §2](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L56-L90) is whether the same tests can be used on the two sides of a quarter turn. The free projection need not commute with the turn. We show why the **whole system of zero readings** is preserved. This also determines when the coefficients computed by two different systems must agree.

## 1. Free band on the real cover

Use [Bands (1)–(5)](../overlap_adjoint_20261205/overlap_occupied_bands_dec24.md#L12-L128), with $(j,\theta)=(1,2/(M+1))$ or $(4,1/M)$. Take $M$ any positive integer. A box is represented everywhere by the real finite sum
$$
  \frac1M\sum_{r=0}^{M-1}\cos((2r+1-M)t/2).
$$
Multiplication by $M\sin(t/2)$ telescopes to $\sin(Mt/2)$ by [`box_mul`](ReadingFit/Box.lean). Write $h$ for the product on the four axes. We use the alias representatives $0,\ldots,M-1$. Changing one representative by $M$ adds $2\pi$ to one folded coordinate. It preserves $\sin,\cos$ and multiplies the corresponding box sum by $(-1)^{M-1}$, which disappears in $h^{2j}$. Thus the positive representatives give the same sum as the centered ones. The Lean sum uses the positive representatives throughout.

Put $k=-1+\sum_\mu(1-\cos q_\mu)$ and $\omega=\sqrt{k^2+\sum_\mu\sin^2 q_\mu}$. The [real dispersion estimate](ReadingFit/Wilson.lean) gives $\omega\ge1$. At $p=0$ each nonprincipal alias has an axis with folded angle strictly between $0$ and $2\pi$. Hence $\omega+k>0$ there. The [nonprincipal part](ReadingFit/Terms.lean) $u$ of Bands (2) is smooth at zero, alias by alias.

At the principal alias $q=p/M$ put $D=\omega+k$, $a=\theta h^{2j}$ and $s=\sin q$. These variables cancel the common $M^2$ in Bands (5). Using $s\cdot s=D(\omega-k)$ gives, where $D\ne0$,
$$
 H=D(1+u\cdot u)+2a(s\cdot u)+a^2(\omega-k),\qquad
 b=D/H,\qquad v=(Du+as)/H.
$$
If $z=u+as/D$ denotes the unregularized vector in Bands (2), then $b=(1+z\cdot z)^{-1}$ and $v=bz$. By [`physical_punctured`](ReadingFit/Measured.lean) the original projection on a punctured neighbourhood agrees with
$$
 P=\tfrac12 I+(b-\tfrac12)\Gamma+
       \sum_\mu v_\mu\,i\Gamma\gamma_\mu.
$$
The [orthogonal projection identities](ReadingFit/Band.lean) use the donor Clifford matrices and $v\cdot v=b-b^2$. For the derivatives only a neighbourhood of the real origin is used. In particular the proof needs no global choice of inverse on the torus. $H(0)=2\theta^2$, $D(0)=0$ and all first derivatives of $D$ vanish. The formula thus gives
$$
    P(0)=(I-\Gamma)/2,\qquad
    \partial_\mu P(0)=i\Gamma\gamma_\mu/(2M\theta).
$$
[`first_entry`](ReadingFit/Entries.lean) and [`physical_smooth`](ReadingFit/Measured.lean) are real derivative statements. No estimate on a common complex strip is used or proved.

## 2. Joint tests

A spinor atom is a multi-index, a spin index and an adjoint colour. Doubled weight is $3+2|\alpha|$. The curvature argument of degree $r$ has weight $4+2r$. Every derivative on the profile costs two. [The bookkeeping lemmas](ReadingFit/Names.lean) compare these orders and lists of directions directly with `LatticeDag.FieldNodes` and `LatticeGap.wordWeight`.

Write $P_\beta$ for the Taylor coefficient, including the inverse multi-factorial. [`coeffs`](ReadingFit/Taylor.lean) differentiates in the indicated list order. Define
$$
 B_\beta(i,j)=
 \begin{cases}
  {\bf1}_{\beta=0}\delta_{ij}-P_\beta(i,j)& i<2,\\
  P_\beta(i,j)&i\ge2.
 \end{cases}
$$
Thus $B_0=I$. In the Fourier convention of [the example](STENCIL.md), the projection replaces a test monomial with spin $j$ and order $\alpha$ by the sum of terms with spin $i$ and order $\alpha-\beta$, of coefficient
$$
    (-i_{\rm complex})^{|\beta|}\frac{\alpha!}{(\alpha-\beta)!} B_\beta(i,j),
        \qquad \beta\le\alpha .
$$
Colour stays fixed. In [`dual_pair`](ReadingFit/Monomial.lean) this operation is paired with the coefficient array. Its transpose on readings is `slot`. The original atom occurs once. All other terms have lower degree. This proves [surjectivity at each degree bound](ReadingFit/Reach.lean), first on the four-spin polynomials and hence on either chiral coordinate projection.

Apply this transformation to each of the ordered slots. It preserves their number, and its difference from the identity is strictly lower in the total test order. More precisely, when an array vanishes on lower tests of that length, its projected and bare value at the current word agree. This gives the [joint vanishing equivalence](ReadingFit/Down.lean) by induction. A set closed under descent at each fixed curvature test and profile therefore has the same kernel with or without the spinor projections. Both [menus](ReadingFit/Roster.lean) have this property. Multiplication of the bare entries by their product of spin phases preserves that kernel. At the leading order after the lower subtractions, the usual character is consequently exact.


## 3. Reading matrices

Use the divided powers of the four profile variables. Let $V_n$ be the field space of doubled weight $n$ and $X$ the space of responses at one profile coefficient. The range of $n$ starts at one. The scalar is extracted separately. In [Fields (3)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md#L82-L147) a curvature test fixes an ordered list of derivative orders. We allow any number of such probes. For a probe $a$ the bare sample $S_a x$ is an array on spinor words. Its curvature dependence, including the differentiation of the links, is retained in $S_a$. The coordinates of $P_n x\in V_n$ are the projected entries of those samples of total order $n$. [Tests](ReadingFit/Tests.lean) assumes this formula, separation of the coordinates, the action on the bare arrays and the action on the field coordinates. It does not require $P_n$ to intertwine the turn on arbitrary $x$.

Use pairs $i=(n,\alpha)$ of rank $r(i)=n+2|\alpha|\le d$. The reduced menu drops $(d,0)$, so **every** remaining field level is strictly below $d$. A column $D_m$ sends $v\in V_m$ to a sequence in $X$ indexed by profile orders. It is normalized when the entry read at $(m,0)$ returns $v$ and all other entries of rank at most $m$ vanish. Inserting $D_m v$ at profile derivative $\gamma$ sends the response at $\alpha$ to $D_m(v)_{\alpha-\gamma}$ if $\gamma\le\alpha$, and zero otherwise. These [shifts](ReadingFit/Profile.lean) reflect the use of divided powers.

Let $A$ first assemble the shifted columns with the proposed coefficients, then read them. Its $(i,j)$ entry for $j=(m,\gamma)$ is zero unless $\gamma\le\alpha$. In the latter case, if $r(i)\le r(j)$, we have
$$
 n+2|\alpha-\gamma|\le m .
$$
Normalization makes this entry zero except at $i=j$, where it is the identity. In particular the equal-rank terms require no choice of tie breaker. Start with $v_0=0$ and put $v_{l+1}=y+(I-A)v_l$. The residual vanishes at ranks below $l$ after $l$ steps. Each coordinate $i$ stabilizes at step $r(i)+1$. [The resulting linear map](ReadingFit/Inverse.lean) is a two-sided inverse, even on a dependent product without an a priori global rank bound.

Write $D_*$ for assembly, $P_*$ for reading, and $C(x)=A^{-1}P_*x$. The residual $x-D_*C(x)$ belongs to the joint kernel. On a family of columns commuting with the two turns, turning the residual gives the residual with the turned coefficients, by §2 and uniqueness. Thus $C$ intertwines. If every bare probe of a second system occurs in the first system at the same orders, this residual vanishes also under the second list of readings. With the same columns normalized for both, [the fits agree](ReadingFit/Coincide.lean). Inclusion of samples in one direction suffices. The flat model in [Coordinates](ReadingFit/Coordinates.lean) takes every ordered spinor word, the actual free projection and the columns supported at the exact field weight and profile zero. Its fit reproduces all bare coordinates. It imposes no curvature constraints.

## 4. Building the columns

Apply the reduced list to the incoming response $B_d(v)$ in [Columns (4)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L443-L511). The columns needed by that list have already been built. Write $C_-$ for the lower fit and put
$$
 R(v)=B_d(v)-D_*C_-(B_d(v)),\qquad
 M_d v=P_d(R(v)_0).
$$
When $B_d$ intertwines, so do $C_- B_d$ and $R$. The projected reading in $M_d$ is applied at profile zero **after** the lower readings vanish. Section 2 now gives its character. If $M_d$ is bijective, $D_d=R M_d^{-1}$ intertwines and is normalized. This proves the induction. The [equation and matrix identities](ReadingFit/Equation.lean) read
$$
 B_d=D_* C_-B_d+D_d M_d,\qquad
 (C_- B_d) Q_d=Q_*(C_-B_d),\qquad
 M_d Q_d=Q_d M_d
$$
with $Q_d$ the field action and $Q_*$ the same action taken componentwise. Extending the cutoff never changes a column already built. Hence the fit at any smaller eligible order is unchanged too.

[One sufficient estimate](ReadingFit/Prices.lean) uses a reference $H$, a scalar $a$ and a bound $C\ge0$ with
$$
 \|v\|\le C\|Hv\|,\qquad \|a M_d v-Hv\|\le\epsilon\|v\|,\qquad C\epsilon\le\tfrac12 .
$$
Then $\|v\|\le2C|a|\|M_d v\|$. Finite dimensionality yields bijectivity. No unscaled inverse bound for the physical blocks is asserted.

Finally use [Short distance (8)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L165-L190) on the full menu. Start with the projected field averaged over the Wick stencil of [ColumnTwist](../overlap_column_twist_20270101/). Its symmetry follows from the cover balance and the lifted label. A compatible linear transfer into response space preserves it. Uniqueness for the full menu forces the coefficient identity for any $C$ satisfying the matching equations. [This last step](ReadingFit/Short.lean) takes no linearity assumption on the submitted function $C$. The realization of the responses and transfers in the chosen interacting construction remains a separate requirement.
