# Singlet measurements and the cost of coincident insertions

One physical direction and one compact smearing function suffice at each cutoff. Only upper bounds for the **real parts** of its moments are needed. If the separated words are already bounded and the recovery weights grow slowly, the measurements can be restricted to a small neighborhood of the pair diagonals. The neighborhood may be chosen independently at every fixed order.

[Proof](PROOF.md) · [Lean entry](TargetThinSinglets/Application.lean) · [Joint import](CheckThinSinglets.lean) · [Reproduction](RECEIPT.md) · [Inputs](upstream.tsv) · [Declarations](declarations.tsv) · [Axioms](axioms.json)

## Full measurements

Fix \(m\), \(d=p_m>0\), a cutoff function satisfying `IsCutoff` and \(N=K(m,n)\to\infty\). Use array \(A\), the given \(\beta_{mn}\), and the original gauge law and vacuum. Let \(Z_{uv}\) be the two-by-two bilinear block of \(A.Z_{mn}\). Suppose that eventually there are numbers \(r_{n,u}\) such that
\[
   \sum_u r_{n,u} Z_{uv}=1\qquad(v=0,1).
\]
A singular matrix is allowed. With \(e_u\) the original label, use the field
\(D_n=\tfrac12\sum_u r_{n,u}X.b(e_u)\)
in a bare presentation \(X\) of that array. Write \(S_j(n)\) for `X.value` on \(j\) repetitions of \((D_n,\mathrm{unitTest}_d)\). This prescription includes contact terms, with no separation inside a product.

A sequence is slow if, for every \(\epsilon>0\), its norm is eventually at most \(\exp(\epsilon N)\). A complex reading has an upper bound if its real part is eventually bounded above by a slow real sequence. Bounds may depend on \(m\), the fixed order and the fixed test. The following are equivalent.

* For each fixed \(q\), the integrated absolute centered readings divided by the absolute vacuum have a common slow bound over all ordered component lists of length at most \(q\).
* For each fixed \(j\), \(S_j\) has an upper bound.

[realize](TargetThinSinglets/Witness.lean) uses one presentation. At every cutoff where the recovery equations hold, [any_presentation](TargetThinSinglets/Witness.lean) identifies the readings simultaneously in \(j\) across all choices of presentation and recovering row. There is no growth assumption on the recovering row here. For a fixed \(k\), [finite_test](TargetThinSinglets/SameGrid.lean) characterizes slow growth of the centered mass coefficients through \(k\) by the \(k+1\) readings through \(k\).

[full_comparison](TargetThinSinglets/Application.lean) gives the two projection comparisons for boundedness and cutoff limits under these full measurements, local span, growth of the fitted field matrix and the actual observation bound. The proof assumes neither boundedness nor convergence of the words being compared.

## Measurements near collisions

Suppose in addition that the two entries of the recovering row are slow and the separated words in one presentation are bounded. For \(h>0\), let \(C_{d,h}\) be the [explicit partition weight](TargetThinSinglets/Cells.lean) on \(j\) positions. It lies in \([0,1]\), equals one when some pair has periodic distance less than \(h\), and vanishes when all periodic distances are at least \(13h\). Let \(T(x)\) denote half the sum of the two original centered bilinears at \(x\). Use \(a=d/N\). Form the single signed sum
\[
    a^{4j}\sum_{x_1,\ldots,x_j}
    C_{d,h}(\operatorname{position}_a x_1,\ldots,\operatorname{position}_a x_j)
    \left\langle T(x_1)\cdots T(x_j)\right\rangle_N .
\]
All tuples, including repeated sites, are included. The brackets use one common vacuum. The first assertion above is equivalent to an upper bound for this sum for each \(j\ge2\) and **some fixed** \(h=h_j>0\). In that case the assertion holds at **every fixed** \(h>0\). There is no limit exchange or estimate uniform as \(h\) tends to zero.

[contact](TargetThinSinglets/Physical.lean) uses one bounded presentation. [one_array](TargetThinSinglets/Radii.lean) takes just the separated boundedness part of `OneArray.Products` together with the specified recovery and scale hypotheses. [contact_segment](TargetThinSinglets/Radii.lean) is the finite-order version. In this second argument, separated boundedness is a genuine input. Using it to prove itself by this criterion would be circular.

## Scope

This supplies a criterion for an estimate on the original array. An actual supplier still has to produce the array and the recovering rows, and prove either the full upper estimates or the stated separated and local estimates. A separated-word bound alone does not provide the repeated measurements used here. The continuum existence theorem and its other inputs remain open in this packet.

The [fixed-order result](../target_thin_orders_20270102/README.md) supplies the underlying coefficient criterion. The [two-site geometry](../target_bilinear_contacts_20270101/TargetBilinearContacts/Pairs.lean) supplies the original patch supports. All arguments use the same fitted matrix, period, coupling, cutoff, orientations and normalized functional throughout.
