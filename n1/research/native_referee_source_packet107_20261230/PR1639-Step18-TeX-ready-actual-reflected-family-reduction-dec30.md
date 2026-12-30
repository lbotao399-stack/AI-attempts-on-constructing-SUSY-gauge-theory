% Step18 donor, author b7035a5e, exact source proofs ActualPhysicalEndcap432,
% ActualHeatMidpoint432, ActualReflectionFamily432. Suggested replacement:
\step{18} \emph{Reflection positivity.}
Fix a selected period and a finite family $F_i$ of positive-half words, with supports strictly between the two reflecting planes. On the doubled fine lattice retain the shared boundary links $G$. The fine gauge weight factors as
$W_0(G)W_+(x,G)W_+(y,G)$, with $W_0\geq0$. Each crossing coarse link is the product of its two fine transports into the shared boundary. In the reflected spin frame its two Wilson blocks are the negative of the mixed Gram matrices
$\sum_\ell v_\ell(x)v_\ell(y)^\dagger$ and its reverse. Thus the auxiliary exterior evolution on matrices has generator
\[
 {\cal L}_{xy}M=A_xM+MA_y^\dagger+
                   \sum_\ell D_\ell(x)MD_\ell(y)^\dagger ,
\]
where the channels include both creation and removal. Moving the antiperiodic sign to the exit plane changes the reflected upper letters by a site sign. In the physical order $(\Theta F_i)F_j$ the lower word acts first; the corresponding parity and reflection phases cancel, so that the insertion acts as $M\mapsto F_j M F_i^\dagger$ in the paired frame. This identity uses the whole ordered source, including its prescribed local contacts, and also holds for odd words. The auxiliary matrix is consequently a Gram matrix: absorb $W_+$ into the half endcaps, apply the product approximation to $e^{u{\cal L}}$, and integrate the shared $G$ once with weight $W_0$.

Let $P_{ij},H_{ij}$ be the two compensated marked numerators and $D,E$ their respective compensated integrated partition functions. Use the same physical marked-source functions in both fits. At a fixed period $D$ has a positive limit; for $N$ large the comparison $|D-E|\leq\epsilon$ gives $E>0$. If
$|P_{ij}-H_{ij}|\leq\epsilon$ and $|H_{ij}|\leq C$,
then
\[
 \left|\frac{P_{ij}}D-\frac{H_{ij}}E\right|
       \leq \frac{\epsilon}{D}+\frac{C\epsilon}{DE}=:\eta .
\]
Writing the normalized physical reflected matrix as $M$, its quadratic form satisfies
\[
 \operatorname{Re}\sum_{i,j}\overline{c_i}c_jM_{ij}
             \geq-\eta\left(\sum_i|c_i|\right)^2.
\]
The common marked-history comparison of Step~05 is the input that makes $\eta\to0$ along the fixed-period cutoff sequence. Entrywise convergence of the prescribed correlations in Step~14 therefore preserves positivity. Apply the same finite-family argument to the period sequence of Step~15: every fixed compact test family lies in a common positive half for all sufficiently large periods, and entrywise convergence again preserves positivity. No estimate uniform in the cutoff onset over all periods is needed. The grouped contact prescription of Step~16 is kept in both readings; continuity of those completed distributions extends the conclusion to the positive-half test space.

% Reader-facing remaining lemma: the common marked-history estimate in Step05,
% actual normalized marked coefficients in the same selected physical cutoff
% sequence, is the sole quantitative comparison premise in this reduction.
% Do not recast this as an exact finite-cutoff overlap reflection theorem.
