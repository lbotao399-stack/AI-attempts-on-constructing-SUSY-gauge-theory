# A fixed-order criterion for the actual centered words

Fix a period \(m\), let \(N=K(m,n)\to\infty\), and use the given cutoff \(c\) and couplings \(\beta_{mn}\). Write \(R_N\) for `nativePoly N β c true`, the centered mass polynomial divided by the original vacuum. Write \(A_N(P)\) for `centeredPrice β c P`, the integrated absolute centered reading of an ordered component list. Denote the original vacuum by \(Z_N\). Call a sequence slow if its norm is eventually at most \(\exp(\epsilon N)\) for each \(\epsilon>0\).

[TargetThinOrders.centered_iff](TargetThinOrders/Criterion.lean) proves that the following two assertions are equivalent.

1. For each fixed \(q\) there is a slow bound on \(A_N(P)/|Z_N|\), simultaneous in all lists of length at most \(q\).
2. For each fixed \(j\), the scalar sequence \([t^j]R_N(t)\) is slow.

All coefficients and prices here belong to the **same lattice array**. There is no assumption on the growth of the bounds with \(j\). The equivalence includes fields with massless zero modes.

[Proof](PROOF.md) · [Joint import](CheckThinOrders.lean) · [Reproduction](RECEIPT.md) · [Source pins](upstream.tsv) · [Declarations](declarations.tsv) · [Axioms](axioms.json)

## The two finite bounds

Let \(k=\lfloor q/2\rfloor\). For \(|P|\le q\), [centered_order](TargetThinOrders/Centered.lean) gives
\[
 A_N(P)\ \le\ 2^k(2^{k+1}+2)|Z_N|
                 \sum_{j=0}^{k+1}|[t^j]R_N(t)|.
\]
The number of coefficients on the right is independent of the dimension of the fermion space. In the other direction, take the original ordered roster of \(6N^4\) complete charge pairs. Let \(P_I\) list both components of each pair in the inherited order for the sublist \(I\). Then [occupation](TargetThinOrders/Identity.lean) and [count](TargetThinOrders/Cardinality.lean) give
\[
 |Z_N|\, |[t^j]R_N(t)|=\sum_{|I|=j} A_N(P_I),
 \qquad \#\{I:|I|=j\}=\binom{6N^4}{j}.
\]

## Application and remaining input

[finite_compare](TargetThinOrders/Application.lean) needs only a finite initial segment of the scalar sequence for any one word and sufficiently large **fixed** projection radius. The order can depend on both choices. [scalar_array](TargetThinOrders/Application.lean) recovers equivalence of boundedness and of cutoff convergence for the original and projected readings, preserving the subsequence and the proposed limits.

These applications retain the bare realization, local span, slow fitted observations, slow entries of the mixing matrix, positive periods and diverging grids. The actual interacting estimates for the scalar coefficients are still required. A [single positive mass](../target_thin_pressure_20270102/README.md) with slow inverse and slow pressure ratio suffices. [Mixture](TargetThinOrders/Mixture.lean) and [Separation](TargetThinOrders/Separation.lean) show why the converse fails for abstract spectral mixtures. This example makes no claim about the physical gauge measure. The full construction and the sharp physical comparison remain outside the result.

Research contribution by Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. Gemini Neon assisted with research cross-checks on public sources.
