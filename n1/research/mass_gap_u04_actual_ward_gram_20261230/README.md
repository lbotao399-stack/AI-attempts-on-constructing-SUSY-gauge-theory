# All ordered gluino words from one spectral trace on the actual lattice

**The finite determinant identities and comparisons are unconditional at their stated regulator hypotheses. The uniform interacting trace estimate is open.** The main new implication is [`many_rows`](WardGramCells.lean), with the physical trace test [`slot_profile`](WardGramSlotSource.lean). These results use the original numerator and vacuum. No mark-dependent fit or change to the action is made.

For any even positive side in lattice units, denote the ordered U01 Majorana matrix at mass $m\geq0$ by $A$. Write $W(A,F)$ for the actual undivided word with the $k$ rows of $F$ in their given order. The rows may depend on all links. Three steps separate the algebra from the missing physics.

1. [An exact polynomial identity](determinant.md) holds on every positive-density background. Even at $m=0$ and $\mathrm{Pf}(A)=0$,
   $$W(A,F)^2=\det\begin{pmatrix}A&F^T\\ F&0\end{pmatrix}.$$
   For a contraction $A$ the absolute value is at most the product of row lengths. This has constant one and no pairing count.
2. [Lift only the small singular values](filter.md). With $t>0$, $p$ a positive integer, and all singular values counted with multiplicity, put
   $$\rho_t=\prod_i(\sigma_i^{2p}+t^{2p})^{1/(4p)},\qquad
     h_t=\sum_i\frac{t^{2p}}{\sigma_i^{2p}+t^{2p}}.$$
   Then $|W(A,F)|\leq \rho_t\prod_j(\|F_j\|_2/\sqrt t)$, with $1/\sqrt t$ applied **per row**. In the physical units of the U01 smear with $t=a$ this row factor is exactly $(a^4\sum_i|f_j(i)|^2)^{1/2}$.
3. [A first moment with sharp exponent](profile.md). Let $Z_t=\int g_\beta \rho_t$ on the original product Haar space. Its value at zero is the original vacuum integral. Suppose at $t=a y^r$ for $0<y\leq1$ we have
   $$\int g_\beta \rho_t h_t \leq C\,V\,y\, Z_t,$$
   with integer $r>0$ and $V$ cells. Then $Z_a\leq \exp(rCV/2)\,Z_0$. Thus every ordered word of up to $k_0 V$ physical linear rows of length at most $L\geq1$ has absolute normalized read at most $(e^{rC/2}L^{k_0})^V$. There is no filter order $p$ in the exponent.

The test has no adjustable representation of the word. For $p=4$, [two positive-mass solves](columns.md) per input slot suffice. The test is on a specified positive determinant weight. A result for the original Pfaffian distribution alone would need a further argument to control this weight. [The free AP calculation and the flat toron obstruction](free.md) show why the test has physical units $a^4$ and why a uniform estimate at each link configuration fails.

## Where the proof stops

These are U01 **ordinary linear** rows. The [scope and input map](inputs.md) separates them from a selected renormalized composite label, a centered local polynomial, a replacement in a full retained history, and the complete B6 bound. No proof of the interacting first moment, uniform physical dictionary, or gap is asserted. No score change.

[Verification instructions and case coverage](replay.md) · [Pinned inputs](inputs.json) · [Strict verifier](verify.py)

## 中文摘要

对原始 SU(2) 伴随重叠格点的任意有序线性胶微子插入，未除真空的系数平方等于一个加边矩阵的行列式。零质量、真空 Pfaffian 为零和插入饱和零模均包含在内。利用同一矩阵的谱滤波，只需验证一个与插入词无关的加权一阶矩估计，即可得到随物理格块数至多指数增长的界。每个插入的物理 $L^2$ 因子保留完整的 $a^4$。四次滤波时，估计可由正质量正规矩阵连续求解两次后的单列平方和给出。相互作用测度下的一致估计与复合场的实际重整化识别仍待证明。
