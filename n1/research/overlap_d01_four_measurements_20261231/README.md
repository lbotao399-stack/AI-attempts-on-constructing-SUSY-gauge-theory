# Four ordered slots through zero sea mass

[Lean entry](SeaFour/Result.lean) · [Proof](PROOF.md) · [Source and scope audit](SOURCES.md) · [Verification](REPLAY.md)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), supplemental adjoint overlap D01.2. Human operator Shaoyang Guo (guoshaoyang-pku). AI assistance by GPT-6.3 Astra. 31 December 2026.

Two independent height choices can share a **single** physical Pfaffian through zero mass. The result covers absolute sums of four-slot cells and their total variation. It also recovers the literal ordered word, including unit contractions, and bounds a subtraction in any one of its four positions. The integrated bound needs two **first moments** on the same record.

There is a qualification at a two-dimensional complex kernel. The three double-kernel matchings cancel together. Their individual positive-mass values can have poles. All statements below use that cancellation before exposing cells to independent tests.

## 1. Finite regulator

Use the actual four-dimensional SU(2) adjoint overlap data in [the finite input](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean). A record has law $\mu$ with the original product Haar link marginal, gauge factor $g$, Pfaffian $p_m$ and density $d_m=g p_m$. Write $Z_m=\int d_m\,d\mu$. Keep fields and auxiliaries fixed as the dimensionless mass moves. Fix $0<t\le1$. At a distinct singular height $c$ of the massless overlap $D$, use the entire right spectral projection $E_c$. Write $K_m=D_m^{-1}(1-D)$ for $m>0$.

A projected line with rows $f,k$ has the form

$$
 B_c(m)=(1-\theta m)\alpha fE_cK_m k^*+\gamma fE_c k^*,
 \qquad 0\le\theta\le1,\quad |\alpha|,|\gamma|\le1.
$$

The second field in this convention is the charge partner of $k$. With $(\theta,\alpha,\gamma)=(1,1,1)$ this gives the raw inverse. With $(0,1,0)$ it gives the centered inverse. At each ordered pair $(c,d)$ take two such lines, with independent parameters, and form

$$
 V_{cd}(m)=d_m B_c(m)B'_d(m).
$$

Use this formula on the available cells at positive mass. Assign zero to the excluded double kernel throughout. Use the continuous extension at zero from [Atom](SeaFour/Atom.lean). On records with $g=0$ use zero throughout. The convention, its exact relation to raw words and its limits are proved in [§1 of the proof](PROOF.md).

## 2. Independent choices and the common bound

Fix two finite row families $F=(f_i)$ and $H=(h_j)$ on each draw. Each cell can choose **both** left rows from their respective families by linear combinations of coefficient $\ell^2$ norm at most one. The right rows $k_{cd},l_{cd}$ satisfy just the joint bound

$$
 \sum_{c,d}\|E_c k_{cd}^*\|^2\|E_d l_{cd}^*\|^2\le B^2,\qquad B\ge0.       \tag{1}
$$

For example two fixed right rows of squared norms at most $B$ suffice. A [panel](SeaFour/Panel.lean) also chooses its own finite nondecreasing list in $[0,t]$ for every cell. Let $L(v)$ be the sum of absolute successive increments along that list, and $m_0$ its first member. Define

$$
 T=\sum_{c,d}\max\bigg\{|V_{cd}(m_0)|,
 \frac{L(V_{cd})}{8},\frac{L((Z_0/Z_m)V_{cd})}{8}\bigg\}.
$$

This controls joint masks of modulus at most one by triangle inequality. All choices may depend on the record. Rows and line parameters stay fixed along their cell's list. For a family $F$ put

$$
 E_F=d_t\sum_i\big(\|f_i K_t\|^2+\|f_i\|^2\big).
$$

Suppose $E_F,E_H$ have integrable majorants with integrals at most $P_F Z_t,P_H Z_t$. For every deterministic $R>0$ there is one integrable $A\ge0$ with

$$
 \sup_{\text{panels}} T \le A,\qquad
 \int A\,d\mu \le B (P_F/R + R P_H) Z_t.                       \tag{2}
$$

See [joint_grant](SeaFour/Cover.lean). The bound is pointwise under the supremum. It does not need a measurable maximizing selector. It uses the two energies separately, without an independence assumption or a product moment.

## 3. Original word and physical scales

When $\sum_j\|h_j\|^2\le B$ on every draw, the same $A$ controls the original gauge-weighted four-slot word. The first slot is synthesized from $F$, the next two from $H$, the fourth is arbitrary with squared norm at most $B$. For a subtraction, any one slot may be changed if its difference is synthesized from $F$ and the other three satisfy these conditions in their original order. For either word the size, total variation and variation with the changing divisor $Z_0/Z_m$ are bounded by $3A,21A,24A$ respectively. These statements include zero. See [Words](SeaFour/Words.lean) and [Difference](SeaFour/Difference.lean).

At $B=aP$ with counting mesh $0<a\le1$, [Scales](SeaFour/Scales.lean) gives the following bounds for $\int A/Z_t$. Each family has squared counting norm at most $aP$. Measured energy costs at most $aP$ per family before the contact. Retained families use [the chiral inputs](../overlap_d01_retained_pairs_20261231/SeaChiral/Records.lean) with summed source budget $P$. For a defect the summed budget is at most $\delta^2P$, $\delta\ge0$.

| First family | Second family | Upper bound |
|---|---|---:|
| Measured | Measured | $4a^2P^2$ |
| Measured | Retained | $5aP^2$ |
| Retained | Retained | $6P^2$ |
| Retained defect | Retained | $5(\delta+a)P^2$ |

At $y=a^2 e^{-\tau}\le1$, $t=y/2$, assume the original scalar bound $Z_y\le(1+K(e^{-2\tau}+w))Z_0$, $K\ge0$, $w\le e^{-2\tau}$. To express the table in units of $Z_0$ multiply by $1+2K e^{-2\tau}$. [replacement](SeaFour/Result.lean) and [read_difference](SeaFour/Response.lean) then give the size and variation of the integrated subtraction divided by its **own** $Z_m$, requiring measurability at each fixed mass. They hold for one record law, even when the rows use shared random draws.

These are finite, conditional comparisons. The all-retained bound alone gives no decay. A positive residual of order $a\rho$ at fixed $\rho>0$ lies beyond this microscopic interval for large cutoffs. The source hypotheses for a new defect, further occupied slots, physical contact propagation and the continuum and volume limits remain separate. No ledger change is requested.
