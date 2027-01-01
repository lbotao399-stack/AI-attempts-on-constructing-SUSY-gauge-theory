# Ordered spectral insertions at every fixed even degree

[Lean entry](SeaRoster/Result.lean) · [Proof](PROOF.md) · [Physical sources and scope](SOURCES.md) · [Verification](REPLAY.md)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), supplemental adjoint overlap D01.2. Human operator Shaoyang Guo (guoshaoyang-pku). AI assistance by GPT-6.3 Astra. 31 December 2026.

A first moment of the energy of each original row controls **every fixed degree on the part with at most two low contractions**. This includes six slots with one high contraction, eight with two, and ten with three. For the literal field word, the same estimate controls a whole path down to zero mass. If a term escapes this estimate, at least six distinct low frame columns must be visible to the inserted rows.

The estimates have different domains. At the upper positive mass one can sum the absolute values of the individual centered matching terms. Down to zero mass keep the signed sum at fixed slot labels intact. Taking absolute values across matchings before removing the zero can fail even in one quartet.

## 1. Data and labels

Use a fixed original regulator, the complete four-spin, three-color adjoint rows as in the [finite source](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean), and the full gauge density $g$. The common history measure $\mu$ has the original link marginal. Conditional auxiliary draws may be shared. Write $p_m$ for the vacuum Pfaffian, $Z_m=\int gp_m\,d\mu$ and

$$
D_m=D+m(1-D),\qquad A_m=D_m^{-1},\qquad K_m=A_m(1-D).
$$

Only positive masses use this inverse. The true ordered coefficient at zero is a polynomial evaluation. $D$ in this display denotes the overlap. Below, $D_*$ is a bound for a frame of rows.

Fix $0<t\le1$ and a finite frame $(F_i)$ of possibly history-dependent rows. Suppose $\sum_i\|F_i\|^2\le D_*$ on every history. Assume the singleton receipts of [Singleton](SeaRoster/Singleton.lean) at $t$. In particular they imply

$$
\int g p_t\sum_i \|F_i K_t\|^2\,d\mu\ \le\ PZ_t .
$$

This is a joint first moment. No independence of rows, conditional replacement of $Z_t$ or second moment of this energy is used.

Let $d=s+2$, $s\ge0$. Each of the $2d$ ordered slots has its own label $p_j$ in the finite set of distinct native heights. A slot is projected on the right by $E_{p_j}$. Before projection its row can be any synthesis of the frame with coefficient square sum at most one. The rows and a complex multiplier of modulus at most one may depend on the history and the **entire** label tuple. They stay fixed along the mass path. A selected integral requires measurable selected readings. The common integrable upper bound applies even to the pointwise supremum.

For $b>0$, keep the tuples with at least $2s-1$ slots at heights $\ge b$. When $s=0$ keep everything. Every nonzero matching pairs equal labels, so the test requires at least $s$ high contractions. It is equivalent on the contributing tuples to allowing at most four low slots.

## 2. Positive sea mass, centered kernel

Put $N_s=(2s+3)!!\binom{s+2}{s}$. Use the kernel $K_t$ with the original charge and ordering. Let $L_p$ be the sum over ordered Wick matchings of the **products of absolute line values** on tuple $p$ before multiplying by the density. The [formal bound](SeaRoster/Result.lean) is

$$
\frac{1}{Z_t}\int g p_t \sum_{p\ \mathrm{kept}} L_p\,d\mu
\ \le\ N_s (D_*/b)^s D_* P.
$$

The constants $N_0,N_1,N_2$ are $3,45,630$. Arbitrary bounded deletions among those matching terms respect the bound by domination. This is a statement about the expanded numerator. It does not define a new covariance obtained by dividing by a compressed minor.

At six slots, write $D_*=LaX/\beta$, $P=K\beta/a$, $b=aB$. The price is $45 L^2 K X^2/(\beta B)$. [Rates](SeaRoster/Rates.lean) also proves decay at every larger fixed order from the six-slot rate when $D_*/b\le1$ eventually. The source identification and the assumptions for this application are in [the source audit](SOURCES.md).

## 3. Raw fields along the closed interval

Use the original ordered field word with all contacts. Sum the selected coefficients over the same kept tuples, including the gauge factor, and call this $Y_m$. With $H=(1+1/b)D_*$ put

$$
M_s=2N_s H^s D_* (P+D_*).
$$

Then $(\int Y_m\,d\mu)/Z_t$ has supremum norm at most $M_s$ on $[0,t]$ and total variation at most $(1+3d)M_s$. There is also a common majorant for the sum of the costs of separate meshes for every tuple. For the moving divisor $Z_m$, a further budget $Z_t\le R Z_0$ gives norm bound $RM_s$ and variation bound $(2+3d)RM_s$. See [Normalization](SeaRoster/Normalization.lean), [Sampling](SeaRoster/Sampling.lean) and [Vacuum](SeaRoster/Vacuum.lean).

For a fixed unmasked roster summing **all** tuples recovers the original word exactly. If, for every selected roster, the rows see at most five low columns in the native eigenframe, the omitted terms vanish identically at every mass. [with_five](SeaRoster/Result.lean) gives the full estimate on that class. This criterion includes the case of a low space of complex dimension at most five. Visibility here means nonzero projection on a specified column. The criterion by columns can depend on the frame inside a degenerate eigenspace.

## Scope boundary

At higher degree a single high pair generally leaves too many unpriced low pairs. The result requires the stated number of high pairs, or an independent reason for the rest to vanish. The all-low six-slot estimate, the occurrence of sparse visibility in the interacting measure, the singleton input for arbitrary new rows, and propagation of the complete physical source family are open here. No change of the accepted trajectory, milestone or score is requested.
