# The finite-list argument

The source is [the rapid Ward proof, end of §4 and §5](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). The theorem [from_measurements](TargetWardExponential/Final.lean) first chooses separation tests from the frames. Given readings with the required admissibility and centered singleton hypotheses and one symmetric system with its smeared identities, it obtains **one** collection of base coefficients. Only then are the ordered rosters, joint tests, exteriors, directions, and reflection halves quantified. The choice uses [the prior simultaneous extension](../target_contact_jets_20270102/TargetContactJets/Array.lean).

## 1. Ordered subsets

Fix a finite ordered set \(J\) of occurrences and parity \(p\). Write \(e\) for the table supported at the empty set with value one there. For disjoint \(a,c\) write \(\epsilon(a,c)\) for the sign of shuffling their concatenation into order, counting only odd crossings. The product inherited from the [graded cluster argument](../target_graded_clusters_20270102/PROOF.md) is
\[
 (F*G)(s)=\sum_{a\subseteq s}\epsilon(a,s\setminus a) F(a)G(s\setminus a).
\]
For an even table \(U\) with zero constant term set
\[
 E(U)=\sum_{k=0}^{|J|}U^{*k}/k!,\qquad C_U Z=E(-U)*Z.
\]
The [Taylor](TargetWardExponential/Taylor.lean) and [inverse](TargetWardExponential/Inverse.lean) calculations are finite. Each nonempty factor consumes a disjoint occurrence. Thus \(E(U)E(-U)=e\), and \(C_{-U}C_U Z=Z\) for every exterior \(Z\). A contact column vanishes in arities zero and one by the empty-column convention and the centered singleton conclusion. Each factor then consumes at least two occurrences. The [half-degree bound](TargetWardExponential/Blocks.lean) cuts the exponential at \(\lfloor |J|/2\rfloor\). The [price recursion](TargetWardExponential/Price.lean) gives an explicit weighted bound for the resulting table at fixed roster. The [restriction identities](TargetWardExponential/Restriction.lean) and [separation formula](TargetWardExponential/Separated.lean) retain the order signs.

## 2. Which equations are cancelled

Define \(m_i F(s)=\epsilon(\{i\},s) F(s\cup\{i\})\). Its derivative rule is used only when \(i\notin s\). For a set \(L\) of marked slots and coefficients \(A_i\) of matching parity put \(D F=\sum_{i\in L}A_i*m_i F\). This is an even operation on subwords avoiding \(L\). Write \(=_{S}\) for equality at **every** subset of \(S\). If \(L\cap S=\varnothing\) and \(DZ=_{S} b*Z\), the [marked product rule](TargetWardExponential/Twist.lean) and [finite exponential rule](TargetWardExponential/Action.lean) give
\[
 D(C_U Z)=_{S}(b-DU)*C_U Z.
\]
No division by \(Z\) occurs.

The registration step is essential. A [sheet](TargetWardExponential/Sheet.lean) attaches to a subset either no column or one label, the correct number of positions, a budget and a smooth compact **joint** test. Its reading \(U(s)\) is the common diagonal distribution with that budget on that test. Only even subsets may have active columns. For each \(s\subseteq S\), [Registered](TargetWardExponential/Placement.lean) requires a row, a momentum point, and an enumeration of its terms by \(i\in L,\ a\subseteq s\). At \(c=s\setminus a\) the index and coefficient are
\[
 \{i\}\cup c,\qquad \epsilon(a,c)A_i(a)\epsilon(\{i\},c).
\]
A term must either vanish with its assigned contribution or be an unflipped atom with that factor and the actual incident column, including its adjusted budget. The row's right side at the point is \(b(s)\). [Expansion and registration](TargetWardExponential/Registration.lean) now give \(DU=_{S}b\). The data to be supplied are the placements and the original identities. No new independent choice of the value of \(DU\) is allowed.

## 3. Equation directions, brackets and iteration

[Paired](TargetWardExponential/Loss.lean) compares two fresh marked occurrences on each spectator subword, keeping the shuffle sign. Both columns are absent or the higher one uses the very same joint test and label with budget raised by \(2k\). When the initial marked readings agree, the new difference (higher minus lower) equals
\[
      (m_i-m_j)C_U Z=_{S}-(m_i U-m_j U)*C_U Z .
\]
Here the minus sign in front of the parenthesis expresses the exponential rule. In the Lean statement the right side is written as `loss * C_U Z` using the signed definition of the omitted band. The equality of the two initial readings is an explicit hypothesis.

For disjoint fresh direction sets, apply each old identity also on the subwords with the other marks included. [Exchange](TargetWardExponential/Exchange.lean) cancels the two second marks in the commutator. The [first-order bracket](TargetWardExponential/Bracket.lean) retains both differentiated coefficient functions. [joint_direction](TargetWardExponential/Registration.lean) proves that this bracket annihilates the changed exterior and that on \(U\) it gives \(D_1 b_2-D_2 b_1\). Recovering a number from an old identity via [the connected logarithm](TargetWardExponential/Vacuum.lean) uses a normalized even vacuum series. This condition is confined to that reading. [Iteration](TargetWardExponential/Iteration.lean) conjugates a finite list of fresh operations with the shifts \(F\mapsto D F-(D U)*F\), so that new operations differentiate earlier coefficients too. [Removing odd marks](TargetWardExponential/Odd.lean) gives the anticommutator identity.

## 4. Reflection on the chosen family

The [one-sided test lemma](TargetWardExponential/Wall.lean) uses a continuous real linear functional vanishing on the diagonal and positive on some vector. If the joint smooth test vanishes in the positive half-space then all its derivatives vanish on the diagonal by continuity from that half-space. Thus every finite jet there vanishes. A pair of distinct ordered time slots, also on touching closed halves, supplies such a functional by [time_order](TargetWardExponential/Time.lean).

Let \(\theta\) embed an ordered half \(S\) into its mirror, reverse the order, preserve grade and place every reflected occurrence before the original half. The matrix is indexed by all subwords of \(S\). Require the wall condition for crossing columns within this family, and conjugacy on the two halves by one symmetry of the data. Then crossing blocks vanish and single-half blocks are conjugate. Put
\[
 T_{c,s}=\mathbf 1_{c\subseteq s}\epsilon(s\setminus c,c) E(-U)(s\setminus c).
\]
The [sign and deletion calculation](TargetWardExponential/Deletion.lean) yields
\[
 G(C_U Z)=T^*G(Z)T,\qquad G(Z)_{a,b}=Z(\theta a\cup b).
\]
The [opposite change](TargetWardExponential/InverseMatrix.lean) gives the inverse matrix, hence the exact kernel test, rank equality and both directions of [positive semidefiniteness](TargetWardExponential/Quadratic.lean). [Restriction to the reflected family](TargetWardExponential/Subfamily.lean) avoids requiring a support test outside it.

## Physical scope

All four steps are exact conditional implications for the construction. The sector estimates, the actual untruncated smeared equations and symmetry, placement of the physical rows with their original exteriors, and the support and conjugacy of their tested columns must still be furnished on a common realization. In particular no independent vanishing of each plateau contact, estimate uniform in the size of an unrestricted roster, or existence of the interacting theory is inferred.
