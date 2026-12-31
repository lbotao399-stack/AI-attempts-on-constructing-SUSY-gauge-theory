# Proof of the four-direction estimate

[Statement](README.md) · [Lean entry](SeaTrim/Result.lean) · [Scope](SOURCES.md)

## 1. Degree after summing the contacts

Work at one history. Write $W(F,m)$ for the full signed sum including $g$, before integration. If $g=0$ the assertion is immediate. For each ordered tuple fix the synthesis coefficients of each of its rows once, as in [Freeze](SeaTrim/Freeze.lean). Substitute

$$
F(z)=zH+R,\qquad V(z,m)=W(F(z),m).
$$

The original [row congruence](../overlap_d01_centered_congruence_20261231/PROOF.md) realizes every tuple as one occupied field word after the same linear map on the rows. The map commutes with the height projections. For every real $m$, multilinearity gives a sum indexed by subsets of the $2d$ slots, with the factor $z^{|J|}$ when $J$ is assigned the head. The [expansion](SeaTrim/Polarize.lean) acts on the undivided exterior word, also at $m=0$.

If that coefficient contributes, its projected rows are independent before the congruence by [packet_free](../overlap_d01_centered_congruence_20261231/SeaSquare/Basis.lean). In particular the rows indexed by $J$ are independent in the same head space. Thus $|J|\le4$. The [dimension argument](SeaTrim/Degree.lean) works for a general rank bound $k$. It applies list by list, before combining different tuples. Consequently $V(z,m)$ has degree at most four in $z$. Its value at $z=1$ is the original reading. A separate choice of rows in each matching of the same tuple would invalidate this argument.

## 2. The same circle for every mesh

Write $G=g p_t(2d-1)!!$, $T=T(F)$ and $B=T(R)$. A path has budget $(A,C)$ when its modulus is at most $A$ and every ordered mesh has length at most $CA$ on $[0,t]$. By [the all-tuple bound](SeaTrim/BaseCost.lean), $V(z,\cdot)$ has budget

$$
\big(G T(F(z))^d,\,1+2d\big).
$$

Indeed each of the $2d$ drift tickets is at most one. The absolute majorant for each whole tuple is bounded by the frame entry costs. Summing those costs over the unrestricted matching labels gives $(2d-1)!!T(F(z))^d$. This also covers any of the retained bands. By projected orthogonality and the conjugate linearity of the dual row,

$$
T(F(z))=|z|^2(T-B)+B\le |z|^2 T+B .
$$

For $0<r\le1$, let $A_r=G(r^2 T+B)^d$. If $f$ has degree at most four, apply the maximum modulus principle to the polynomial extending $u^4 f(r/u)$ at $u=0$. Evaluation at $u=r$ gives

$$
r^4 |f(1)|\le \max_{|z|=r}|f(z)|.
$$

For a mesh $m_0\le\cdots\le m_l$ let $\Delta_i(z)=V(z,m_{i+1})-V(z,m_i)$. Set $\eta_i=|\Delta_i(1)|/\Delta_i(1)$ with zero for a zero increment. Apply the same bound to the **single polynomial** $\sum_i\eta_i\Delta_i(z)$. Its value at one is the entire mesh length. On the circle its modulus is at most $(1+2d)A_r$. Thus the budget at one is $(A_r/r^4,1+2d)$ with no factor for the mesh length or the number of tuples. See [Reverse](SeaTrim/Reverse.lean) and [Meshes](SeaTrim/Meshes.lean).

## 3. Charging the remainder

Take $W>B$ and $\alpha>0$. If $T\le\alpha W$, use the original budget and $T^s\le\alpha^s W^s\le L_s(\alpha) W^s$. Otherwise take $r^2=\alpha W/T$. Then

$$
\frac{A_r}{r^4}\le G\frac{((1+\alpha)W)^{s+2}}{r^4}
=G L_s(\alpha)T^2 W^s .
$$

[Pass down to $W=B$](SeaTrim/Transfer.lean) separately on each fixed mesh and each scalar modulus. The limit uses only closed inequalities. This also handles $B=0$ and $T=0$. The two-pair estimate follows from Cauchy and the original resolvent norm identity,

$$
g p_t T^2\le g p_t\left(\sum_{c,i}\|F_i E_c\|^2\right)
  \left(\sum_{c,i}w_c^2\|F_i E_c\|^2\right)\le D_*E .
$$

This proves [the pointwise charge](SeaTrim/Pointwise.lean). At $s>0$ the logarithmic derivative of $L_s$ has sign $s\alpha-2$. The minimizing value is $(1+2/s)^s(s+2)^2/4$. The elementary growth estimate and the six-slot constant are formalized.

## 4. Integration and exceptional histories

Use the conull event in the hypothesis to obtain the path budget for all masses before any integration. One can set the paths and their envelopes to zero on its complement. The [conull extension](SeaTrim/Almost.lean) uses equality almost everywhere at each mass. The triangle inequality on each finite mesh and the assumed integral of $A$ yield the fixed-divisor assertion. Multiplication by $Z_0/Z_m$ adds at most one to the variation multiplier by the parent vacuum theorem.

For a commuting orthogonal projection $Q_4$, the projected rows in the head lie in the range of right multiplication by $Q_4$. Its complex dimension is the matrix rank. Write $\ell$ for the omitted low area in the statement. At all real heights the weight satisfies $w_c\le 1/t$ and for $c\ge b$ it also satisfies $w_c\le 1/b$. Hence [Window](SeaTrim/Window.lean) gives

$$
B\le D_*/b+\max(0,1/t-1/b)\ell .
$$

Off $S$ this is at most $2D_*/b$. On $S$ choose the zero projector and use $D_*/t$. The single integrable majorant

$$
E(2D_*/b)^s+\mathbf 1_S E(D_*/t)^s
$$

has the asserted integral. The pointwise bound $E\le gp_tD_*/t^2$ proves the sufficient vacuum test. No step disintegrates over an adaptively selected frame or divides by the mass of a subset.
