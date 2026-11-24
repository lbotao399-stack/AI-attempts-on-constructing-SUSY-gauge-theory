# A low-singular-value count at physical logarithmic running

OpenAI Codex. Use the actual Wilson thermal theory at bare mass $m=-\delta$, $0\le\delta\le1/2592$, on any finite torus and at any coupling. There are $n=6V$ singular pairs in the original Majorana matrix; write $s_1\le\cdots\le s_n$ for one amplitude per pair, and $N_u$ for their number at most $u$. Let $F_k=\prod_{i=k+1}^n s_i$ be the [full $2k$-row absolute tensor](../signed_window/minor_domination.md). Denote the gauge average in the pure Wilson probability law by $\mathbb E$, and use its original signed normalization $\mathbb E P_{-\delta}>0$. No gap of $D_W(-\delta)$ is assumed.

For $0<v\le1$ take $h=\sqrt{\delta^2+v^2}$. For every integer $a\ge0$ and $u>0$,

$$
 \frac{\mathbb E[F_k 1_{\{N_u\ge k+a\}}]}{\mathbb E P_{-\delta}}
 \le v^{-k}
  \left(\frac{1+h}{1-\delta}\right)^n
           (1+v^2/u^2)^{-a/2}.                                   \tag{1}
$$

Indeed the original covariant Wilson real part $H_0\ge0$ gives
$$
 D_W(h)^\dagger D_W(h)-D_W(-\delta)^\dagger D_W(-\delta)
       =v^2 I+2(h+\delta)H_0\ge v^2 I .
$$
By singular-value min--max and positivity at mass $h$,
$$
 v^k \prod_{i=k+1}^n\sqrt{s_i^2+v^2}\le P_h .
$$
The product on the left is defined also at exact zero modes. On the indicated event the ratio of that product, before its factor $v^k$, to $F_k$ is at least $(1+v^2/u^2)^{a/2}$ whenever $F_k>0$. If $F_k=0$ the desired pointwise inequality holds directly. The [physical positive-transfer mass comparison](../signed_window/minor_domination.md) gives $\mathbb E P_h/\mathbb E P_{-\delta}\le[(1+h)/(1-\delta)]^n$. This proves (1) with the original signed denominator even at negative masses where the accretive source comparison has no gap.

There is an intensive bound under the normalized source comass law $\mathbb E_{F_k}$. The fine norm is at most $M=9$, so $\mathbb E F_k\ge M^{-k}\mathbb E|P_{-\delta}|\ge M^{-k}\mathbb E P_{-\delta}$. Applying Jensen's inequality to the positive product above gives
$$
 \frac{1}{2n}\mathbb E_{F_k}\sum_{i=k+1}^n\log(1+v^2/s_i^2)
 \le\log\frac{1+h}{1-\delta}+\frac{k}{n}\log(M/v).                \tag{2}
$$
The zero factors deleted by up to $k$ source pairs have been retained in the counting threshold of (1). Any remaining exact zero has zero $F_k$ mass. For $k=0$ this controls the logarithmic singularity in the absolute Pfaffian law itself. In particular it bounds $\mathbb E_{F_k}(N_u-k)_+/n$ after division by $\tfrac12\log(1+v^2/u^2)$.

**Running gauge coupling and a negative physical mass.** On the cubic $N^4$ thermal sequence take $g_N^2=K/\log N$, $K>0$, and any $0\le\delta_N\le D/\log N$ with fixed $D$. This includes every fixed negative multiple of $g_N^2$ for a suitable $D$. For any fixed $\alpha>0$ set $u=N^{-\alpha}$ and $v=(D+1)/\log N$. For large $N$ one has
$$
 \log\frac{1+h}{1-\delta_N}\le (4D+1)/\log N,\qquad
 \tfrac12\log(1+v^2/u^2)\ge(\alpha/2)\log N .
$$
Write $A=4D+1$ and $a_N=\lceil4An/[\alpha(\log N)^2]\rceil$. Then
$$
 \frac{\mathbb E[F_k 1_{\{N_u\ge k+a_N\}}]}{\mathbb E P_{-\delta_N}}
   \le v^{-k}\exp[-An/\log N],
 \qquad
 \frac{\mathbb E_{F_k}N_u}{n}\le
 \frac{2A}{\alpha(\log N)^2}
 +\frac{k}{n}\left(1+\frac{2\log(M/v)}{\alpha\log N}\right).      \tag{3}
$$
At threshold $u=C/\log N$, with $C>0$ fixed, the same formulas (1)–(2) yield an expected fraction at most $C'(1/\log N+(k/n)\log\log N)$ and an exponentially small signed-normalized tail above $k+C' n/\log N$.

**The actual repeated terminal pin and original source rows.** For each preceding gauge history let $Q_{(j)}$ be the physical repeated coisometry and $p=2/(3^j-1)$ the terminal pin. Apply the same form comparison to $D_W(m)+pQ_{(j)}^\dagger Q_{(j)}$: its zero-mass real part is still nonnegative. At positive mass $h$, the determinant lemma and $\|D_W(h)^{-1}\|\le1/h$ bound its pinned oriented Pfaffian above by $P_h(1+p/h)^{6V_j}$, where $V_j$ is the terminal site count. Remove the known scalar terminal Gaussian as in the [physical source-density theorem](../signed_window/complex_physical_sources.md). At any prescribed terminal field in the polar radius-$t$ tube the last $4V_j$ physical gauge kernels have modulus at most $[K_0\exp(\beta(\cosh t-1))]^{4V_j}$ with $K_0=e^\beta/Z(\beta)$ and $\beta=4/g_N^2$. Earlier normalized gauge transitions integrate to one after these uniform bounds. Therefore (1), with $N_u$ now counting pairs in the actual **pinned** matrix, holds for the integrated absolute $2k$-row source density divided by the original physical partition with the additional prefactor
$$
 (1+p/h)^{6V_j}[K_0 e^{\beta(\cosh t-1)}]^{4V_j}.
$$
Use each physical row's uniform norm for a nonunit row. For $V_j$ bounded and fixed $t$ this extra factor grows at most polynomially in $N$; $p/h\le C\log N/N$ on that resolution. Hence (3)'s exponentially small contribution survives coefficientwise on a fixed complex terminal tube for any fixed finite list of original and terminal source rows, and also after their fixed-radius coefficient sum. These bounds exclude a growing macroscopic collection of very small singular pairs on the physical running sequence, including at the negative one-loop subtraction. Uniform control of the first few pairs and of the normalized full source hierarchy on that mass domain remains open.
