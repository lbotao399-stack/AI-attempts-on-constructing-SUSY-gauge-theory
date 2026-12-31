# Why a separate filled-cell estimate can be omitted

## 1. The order of quantifiers

Fix the finite set of labels, the capacity $k$ per cell, the cell length $\ell=2ma_0>0$ and a margin $\delta>0$. The period index is $i$, the cutoff index is $N$, the side is $2H\ell$ and the number of cells is $J=(2H)^4$.

In [the original ordered estimate](../lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L83) the cutoff tail must work for all filled words on that period. [EachFilling](FixedWords/Capacity.lean) for the ordinary fields asks for constants $K,r$ chosen before the period, followed by

$$
\text{eventually in }i,\quad \forall H,\ \forall w\text{ filling the grid},\quad
\text{eventually in }N,\quad |W_{i,N}(w)|\le K^J.
$$

All statements about $H$ are conditional on the side equation. A subgrid word also qualifies, by adding empty cells. No passage from pointwise to uniform convergence of the ordered contact error over all lengths occurs.

For the distinction in isolation, the sequences $b_N(j)=(N+1)\mathbf{1}_{j=N}$ tend to zero for every fixed integer $j$, while $\sup_j b_N(j)$ diverges. This example only explains why exchanging the quantifiers would need a proof. It does not model the lattice measure.

## 2. Ordinary fields and the price per cell

Use [ContactIsLowerN](../lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L63). Its choice of $r(A,n)$ is made before the period and before the margin, test bound and accuracy. At a fixed length bound it still gives a common tail over the allowed tests. The [zero-mass clause](FixedWords/Zero.lean) on the exact massless path is used twice, via the actual equalities of renormalizations and the identity for the tied scalar. On the residual path the two contacts are both supplied. [mass_N](FixedWords/Contact.lean) allocates one third of the tolerance to each contact and one third to the ordered mass comparison. It takes the maximum of three derivative orders at the **same** length.

[Transfer to ordinary words](FixedWords/Unorder.lean) uses the convergence of each fixed contact difference. A zero test gives zero for the plain word. Otherwise each factor involving the seminorm through the given order is positive because the order-zero norm is included. Replacing the ordered constant $C$ by $|C|+1$ creates strictly positive slack, including for the empty product at positive side. This absorbs the contact error without changing the derivative order of [ManyFieldsO](../lattice_gap_dag_20261229/LatticeDag/Ordered/Large.lean#L37). Reflection uses finitely many word pairs in each quadratic form. Their errors tend to zero on the same period. Positivity at finite cutoff is never required.

Write $C,d,r$ for the resulting ordinary many-field constants, and set $\varepsilon=\min(1,\delta)$. Filling gives separation and the interior margin at least $\varepsilon$. Every mark costs at most $|C|/\varepsilon^d$ in absolute value, and the word has length at most $kJ$. The volume factor is bounded by $\exp(|C|\ell^4 J)$. Thus [each_filling](FixedWords/Filling.lean) takes

$$
K=\exp(|C|\ell^4)\,\max(1,|C|/\varepsilon^d)^k.
$$

The number of cells is counted even if some are empty. No division by a one-point function is involved.

## 3. Reflection on a fixed period

For the [single-cell estimate](FixedWords/Chess.lean), fix a candidate word violating the desired eventual conclusion, and take an ultrafilter containing its bad cutoffs and all tails. For every filled word, separately, the closed ball of radius $K^J$ contains its values eventually. Compactness gives a limit along **this same ultrafilter**. One may therefore define the limit map on all words and check the hypotheses of the existing chessboard theorem. Each instance of permutation, translation, reflection or positivity concerns only the words occurring in that instance. No intersection of infinitely many tails is used. The limit satisfies the chessboard bound $K$ on one cell. The slack of one unit contradicts the defining bad set. [word_limit](FixedWords/Ball.lean) shifts a fixed ball into a cell and adds the ordinary mass comparison.

For [two cells](FixedWords/Two.lean) use the same construction for a fixed offending pair. The set of limiting absolute values of the allowed pairs is bounded above by the full-grid bound **at this period**. Write $M$ for its supremum. The reflected comparison and seam translations give $x^2\le K_2 M$ for every such value $x$, where $K_2$ comes from a fixed ball for $2k$ marks. If $M>K_2$, then $\sqrt{K_2M}<M$, contrary to the definition of the supremum. The bound $K_2+1$ therefore holds eventually for the fixed pair. This also treats a supremum that is never attained.

## 4. Two seminorms, two limits

Fix labels and compact pairwise disjoint supports. Write $P_s(f)$ for the product of the slot seminorms indexed by the finite set $s$. The [ordinary correlation bound](FixedWords/Ordinary.lean) rescales the input tests, puts back the actual mean and extends from the generating labels by multilinearity. It proves [Price](FixedWords/Price.lean), the first line below. The second line is derived.

$$
\begin{aligned}
&\exists A,s,\ \text{eventually in } i,\quad \forall f,\ \forall\eta>0,\quad
  \text{eventually in }N,\quad |\Lambda_{i,N}(f)|\le A P_s(f)+\eta,\\
&\text{eventually in } i,\quad \exists C_i,t_i,\quad
  \text{eventually in }N,\quad \forall f,\quad |\Lambda_{i,N}(f)|\le C_i P_{t_i}(f).
\end{aligned}
$$

In [windows_of_price](FixedWords/Windows.lean), restrict each Schwartz slot to the closed subspace supported on its compact set. The first line at $\eta=1$ gives pointwise boundedness on a tail. The actual $\mathrm{corrT}$ at each $i,N$ is continuous multilinear. [ChargeWitness.baire](../lattice_gap_dag_20261229/LatticeDag/Witness/Baire.lean) yields a common neighborhood bound at each sufficiently late period. Take a basic neighborhood and scale in every slot. This gives the second line without any uniformity of $t_i$ or $C_i$ in $i$.

[window_limits](FixedWords/Limits.lean) chooses countable tests dense for **every** finite set of Schwartz seminorms. The first diagonal sequence uses all period indices and the dense tests. For each fixed late period the second line extends convergence to arbitrary tests using $t_i$. Pass to this limit in the first line and let $\eta$ decrease to zero. The result for the limiting maps has the same $A,s$ across the periods. These bounds allow the second extraction and extension. [window_shift](FixedWords/Mesh.lean) needs $t_i$ only while approximating a real translation by mesh translations at fixed $i$. The approximation is complete before taking the period limit.

[selection](FixedWords/Selection.lean) yields a single pair of strict reindexings for the ordered-time tests. [converges_fixed](FixedWords/Periodic.lean) starts from a prescribed selection, first thins the large-torus sequences and then uses the retained periodic estimate on the small torus. Composing the thinnings keeps the large-torus limits. No interchange of cutoff and volume is used.

## 5. The construction

The following steps explain why a proof of one-cell boundedness alone would leave an incomplete argument.

* [Comparison](FixedWords/Compare.lean) assembles the ordinary inputs, the comparison of means and the mass-zero comparison on the same data. [Flux](FixedWords/Flux.lean) uses the ordinary estimates on the words actually measured.
* [The reflection step](FixedWords/Far.lean), [Gram forms](FixedWords/Gram.lean), [the time cut](FixedWords/Cut.lean) and [the operator estimate](FixedWords/Operator.lean) use the fixed-word results. The long translations and the mixed board still have to be controlled. The original many-field hypothesis remains available in the board proof.
* [Geometry](FixedWords/Points.lean) obtains one family $G$ of point functions from the rotation argument and uses that family for the label action, the adjoint, the lattice estimates and the derivatives. [Theories](FixedWords/Theory.lean) chooses the mixture on those functions. The [Ward readings](FixedWords/Ward.lean) and the [magnetic branch](FixedWords/Magnetic.lean) use those same choices. In particular, no selection from an unrelated mass or volume occurs here.
* [spin_square](FixedWords/Stage.lean) invokes the mixed action and the rotation comparison of #2414. The full frame still occurs elsewhere in the hypotheses. [on_programme](FixedWords/Programme.lean) feeds the resulting objects to [the construction](FixedWords/Finish.lean). [Existence](FixedWords/Existence.lean) selects the actual coupling and subsequences with the seven hypotheses of #2368. Only [the last four theorems](FixedWords/Final.lean) invoke the mass gap implication.

## Sources and attribution

The starting point is the Lean 4.19 lattice DAG and reconstruction by Hope7Happiness and contributors. The new files adapt many of its proofs. In particular see [Bounds](../lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L917), [Ordered](../lattice_gap_dag_20261229/LatticeDag/Ordered/Root.lean), [the diagonal argument](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/Abstract.lean#L81), [translations](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/Translate.lean#L141), [the two-cell estimate](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/Two.lean#L73), [the periodic comparison](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/PLimits.lean), [reconstruction](../reconstruction_leaves_20261230/Recon) and [the original consumers](../lattice_gap_open_20261230/LatticeOpen). File headers indicate the corresponding arguments. [Source lock](inputs.py) reproduces the exact upstream paths and hashes.

[Hope7Happiness's comment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8248250243) suggested the length-dependent zero-mass contact improvement and pointed to the precedent of [#2309](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2309) for taking the cutoff limit first in Lean 4.32. The present proof works in the Lean 4.19 development and derives the needed limits with its own hypotheses. No Lean 4.32 objects are used.
