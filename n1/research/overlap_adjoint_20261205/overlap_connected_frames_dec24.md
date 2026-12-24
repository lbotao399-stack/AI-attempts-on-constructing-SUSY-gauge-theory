# Uniform terminal rows with link-dependent color frames

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2 and C18 at B08.5.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal prescription](overlap_connected_target_dec24.md) and
[the all-width estimate (1), §3](overlap_joint_cells_dec24.md).
The preceding [conditional theorem](overlap_connected_tower_dec24.md)
through **765681e7b24e3532c7d09faf45a6b5897dd01581** uses fixed
data across levels. Here retain one entire lattice at a time,
with the actual field and the original contact.

## 1. Deterministic envelopes

Let $h$ be any ternary width from $3$ through $N/32$,
$e^{-B\beta}\le m\le e^{-b_0\beta}$ as in the all-width estimate,
$G=mD_m^{-1}$, $\epsilon=10^{-8}$ and $t=m/\sqrt{1-m^2}$.
For a measurable retained spin-color vector $w(U)$ assume only
that $\|w_X(U)\|\le d_X$ at each retained site $X$ and
$\sum_{X\ \mathrm{sites}} d_X^2\le1$, with the $d_X$
deterministic. Then
$$
 \boxed{\displaystyle
  \mathbb E_m\|G Q_h^T w(U)\|^2\le
          C\ell^{1/2}\beta^{-\epsilon/16}(1+(hm)^{-1})^4 .}          \tag{1}
$$
No independence is required between the envelopes' fillings
and the fine field, or between fillings at distinct sites.

Indeed $G^\dagger G=B_t=t^2/(D^\dagger D+t^2)$. Put
$P=Q_h B_t Q_h^T$. The mean of each diagonal site-block
trace of $P$ is at most $C\ell\beta^{-\epsilon/8}$ by the
twelve unit columns of the all-width estimate. The real charge
frames of the mean have the original spin signs. Positivity gives
$\|P_{XY}\|\le\sqrt{\operatorname{Tr}P_{XX}\operatorname{Tr}P_{YY}}$,
so the same mean bound applies to every block norm. Also if
$j$ is the cyclic maximum distance of the two retained sites in
units of the retained grid, the fine cells are separated by
at least $h(j-1)_+$. All-width §3 gives the deterministic
bound $2\exp[-cmh(j-1)_+]$ on the block norm by coisometry.
The geometric mean of these two estimates bounds
$\mathbb E_m\|P_{XY}\|$. The number of sites at distance $j$
from any given site is at most $C(1+j)^3$. Thus the maximum
absolute row and column sums of this scalar matrix are at most
the right side of (1), by the exponential series in $j$.
Apply the Schur estimate with the vector of entries $d_X$.
This proof also works with conjugate input data or a unitary
spin action. There is no volume factor.

## 2. Actual terminal pair

Take $ah\ge\sigma>0$ and the potentially larger mass window
$$
                  a/u\le m\le a,\qquad u\ge1,\qquad u=o(\ell).
$$
Here and below constants may depend on $\sigma$. Use any
measurable field-dependent real color rotation at each site,
assembled in the block diagonal orthogonal matrix $O$ acting
trivially on spin. A deterministic real orthogonal change of
site-color coordinates commuting with spin may be applied
afterwards. This includes dressing **every** site by any
specified paths to common or different anchors, even when
paths overlap. Use this common test frame for the entire
terminal field. It preserves the site charge contact.

Put $c_h=(1-h^{-1})/2$, $s_h=(1+h^{-1})/2$.
The actual raw skew matrix for left sources on this field is
$$
 K=\left(c_h 1+h^{-1}O Q_h D_m^{-1} Q_h^T O^T\right)C^{-1}.
$$
Here a fixed final orthogonal change, when present, is
understood by conjugation. This follows from
[chain (2)](overlap_joint_kernel_dec24.md) with the actual
raw powers restored. At fixed links,
$\|K\|\le c_h+(hm)^{-1}$. Mark the second term by the
singular values of $|D|$ as in [joint series §2](overlap_joint_series_dec24.md).
For deterministic unit vectors $v,w$ in the retained counting norm,
$$
 \boxed{\displaystyle
 \mathbb E_m\|v^T(K-c_h C^{-1})w\|_{\mathrm{var}}
   \le C\ell^{1/4}\beta^{-\epsilon/32}
                  (hm)^{-1}(1+(hm)^{-1})^2 .}                       \tag{2}
$$
The fixed orthogonal change may first be removed from $v,w$.
Before integration the variation is bounded by
$(hm)^{-1}\|G Q_h^TO^T C^{-1}w\|$ by spectral Cauchy–Schwarz
and the unit norm of the other row. Now use (1) with
$d_X=\|w_X\|$. This is uniform in the chosen test frame.
The assertion does not allow a link-dependent rotation that
moves norm between arbitrarily many different sites.

In particular, in the original units, for a bounded measurable
joint gauge observation $b$,
$$
 \left\|\mathbb E_m b(K-s_h C^{-1})\right\|
 \le \|b\|_\infty
 \left[h^{-1}+C\ell^{1/4}\beta^{-\epsilon/32}
                      (hm)^{-1}(1+(hm)^{-1})^2\right].
$$
Here $s_h$ includes the fine contact $h^{-1}$ in addition to
the independent noise. The estimate is on the norm **after**
integration. A uniform fieldwise norm of the difference is not
required. The marked variation in (2) instead integrates the
absolute values for each prescribed pair.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
