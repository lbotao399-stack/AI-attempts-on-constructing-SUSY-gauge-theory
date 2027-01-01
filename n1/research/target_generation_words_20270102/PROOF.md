# From one-sided generation to replacements inside separated words

## Statement and scope

The sources are [Schedule generation §1, lines 48–84](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#1-statement) (Git blob `702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1`) and [the original scalar requirement, lines 72–82](../target_reconstruction_20261230/TargetReconstruction/Statements/MomentumFromLower.lean) (blob `0e223cd8dd2868919e5fa27ae67f019f75d62d65`). We use the conclusion of the estimate in Theorem 1 as data for an implication. We prove the part of the descent of Theorem 2(a) needed for the scalar requirement. There is no use of Theorem 2(b) or Corollary 2.

Let $W$ be a limit of the given periodic laws on disjoint words. Let $A_k$ be the chosen primary labels and $D_\mu$ the smeared derivative actions. We need the identity in every separated slot
$$
 W(p(D_\mu v,f)s)=-W(p(v,\partial_\mu f)s).
$$
We permit a linear combination of jets of the $A_k$ to differ from a label by a vector invisible in every disjoint word. Those words must initially allow all exterior labels. Restricting this nullity test to lower fields would use one of the conclusions too early.

Fix $v\in A_k$, $k\ge 10$, a compact test $f$ and an open $U$ containing its support with compact closure strictly in positive time. A list of primary spectators consists of finitely many positive-time disjoint words beside $U$. Individual supports avoid $\overline U$. Distinct words in the list may have identical supports. The required estimate gives a single finite combination $E_q$ for this whole list, with terms of length at most four supported inside $U$. Their labels lie in the span of $\bigcup_{j<k}A_j$. The empty term is the unit. At all sufficiently large $q$ the reflection norm of
$$
 Z_w=(v,f)w-E_q w
$$
is at most $C r_q^{-4/5}$ simultaneously for the list, with $r_q\to\infty$. [The predicate](TargetGenerationWords/Roster.lean) allows the scale and constant to depend on the test problem. An original sequence of interior levels with $r_q=M_{0,q}$ tending to infinity suffices. This weakening only uses that the errors can be made small. It gives no rate for the final scalar replacement.

We now explain the Lean proof, including the convention required for reflection.

## Cyclic passage and positivity

Write $P$ for label parity applied to every letter of a word, without changing its order. The central right angle $(-1,-1)$ acts trivially on points and by $P$ on the labels. Periodic invariance and eventual separation give $W(Pu)=W(u)$. For one even letter $a$, graded locality gives $W(aw)=W(wa)$. For one odd letter it gives $W(aw)=W((Pw)a)$. Apply central invariance to this last expression. The result in both cases is $W(w(Pa))$. Each arbitrary letter splits by the two parity projectors. Slot linearity and induction then give
$$
 W(uw)=W(w(Pu)),\qquad W(pvs)=W(vs(Pp)).
$$
Here $v$ in the second identity can be a whole word. This [cyclic identity](TargetGenerationWords/Cycle.lean) avoids any need to take the even and odd projections of the approximants or to require parity stability of the lower subspace.

For $R$ use the order-reversing [reflection of the periodic laws](../target_reconstruction_20261230/TargetReconstruction/Periodic/EnergyWords.lean). Its original positivity is for past words. For future words $u_i$ apply it to $R u_i$ with conjugated coefficients and transpose the finite double sum. In every separated context one has $W(pR^2u\,s)=W(pus)$ by [the slot null law](TargetGenerationWords/Involution.lean). A positive-time word and a reflected one have disjoint supports, even when their two unreflected versions overlap. For each fixed list, compactness puts the reflected words in the required torus half eventually. Thus [the future form](TargetGenerationWords/Gram.lean) is
$$
 \sum_{i,j}\overline{a_i}a_j\,W(u_j R u_i)
  =\sum_{i,j}\overline{a_i}a_j\,W((P R u_i)u_j)\ \ge 0.
$$
The equality uses cyclic passage and $P^2=1$. We take $\Theta_+=P R$ for positive time with the reflected string written on the left. In particular there is no extra sign on a right-hand $R$ in the raw tests below. To use any differently specified physical reflection, identify its form on these words or use [primary_generation](TargetGenerationWords/Generation.lean) with its own normalized positive form and estimate.

[Adjoin the empty word](TargetGenerationWords/Vacuum.lean) and apply the two-by-two Schwarz inequality to it and $Z_w$. Since $W(1)=1$, this proves $|W(Z_w)|\le\|Z_w\|$ including null vectors. There is no reconstruction of a Hilbert space in this argument.

## A single approximation for all spectators

The problem is that after two-sided placement the exterior labels need not be primary. Fix $U$ and regard each exterior word $w$ as a row on the interior words $z$, with value $W(zw)$ for admissible $z$ and zero elsewhere. Admissibility of $z$ is independent of the exterior choices under consideration. The [row lemma](TargetGenerationWords/RowClass.lean) proves that a linear combination, a word-null difference and a smeared derivative in any exterior position can be handled in the span of rows. The derivative moves to the test in that position. Its support only shrinks. Induction over the exterior word gives membership in the span of rows of primary words beside the same $U$. No continuity in the label space is needed.

For a finite list of rows and a tolerance $\epsilon$, [testing_list](TargetGenerationWords/Witnesses.lean) finds a finite list of primary rows and a common $\delta>0$ such that **every** linear functional bounded by $\delta$ on this list has modulus at most $\epsilon$ on the original one. For sums combine the lists and use half the tolerance on each. For multiplication by $z$ divide the tolerance by $1+|z|$. The choices are made before the functional is known. Apply the result to evaluation at the proposed interior error, which is linear on rows. We can now choose the approximation on the primary list by the preceding Schwarz estimate. In particular this step requires no uniform bound in the spectator dimension and no Hilbert estimate for derivative spectators.

For arbitrary open $U$ first choose a smaller neighborhood with compact closure inside $U$. Choose one time translation placing this closure and the supports of the entire finite list strictly in the future. Approximate there and [translate the coefficients' words back](TargetGenerationWords/Pullback.lean). Translation invariance is used only on scalar readings. For the pair $(p,s)$ take the right spectator $s(Pp)$ and use the cyclic identity on the target and on every term of the approximant. This covers empty supports and empty words. The entries need no time ordering within a word.

## Descent in twice-dimension

[Finite-list approximation](TargetGenerationWords/Closed.lean) is closed under finite linear combinations and under another such approximation. In the second case first fix an outer combination for the given list. Approximate that combination with the remaining error budget, using its actual finite coefficients.

For a product inside $U$, maintain a prefix of already reduced letters. Isolate the next letter in an open neighborhood whose closure is disjoint from the rest of the product and stays in $U$. Enlarge the list of contexts by the prefix and the remaining suffix. Each new word in the [replacement](TargetGenerationWords/Product.lean) has its prefix in the lower space and a shorter unreduced suffix. This proves closure for products. There is no fixed bound of four on the final lengths. [Strong induction](TargetGenerationWords/Descent.lean) now works with the span of the labels of strictly smaller twice-dimension. For $k<10$ use membership in $M$. The [derivative identity](TargetGenerationWords/Derivatives.lean) moves every remaining jet to a test inside its old neighborhood. This proves the scalar conclusion for all labels under the stated coverage hypothesis.

## Testing directly on the cutoff array

Here is the exact finite reading in [finiteGram](TargetGenerationWords/Finite.lean). Write the entire error as $\sum_i a_i u_i$, with both signs included. Lift each label by any fixed section $\sigma$ of the quotient map $\pi$. Let $\widehat R$ reverse the lifted string, reflect the tests and act by the raw reflection on labels. At common indices $m,n$ read
$$
 g_w(m,n)=\operatorname{Re}\sum_{i,j}\overline{a_i}a_j\,
 X.\mathrm{value}\big(c,\beta,\psi(m),\phi(n),\,\sigma u_j\,\widehat R(\sigma u_i)\big).
$$
The summands retain their order and the common normalization. The individual coefficients need not be positive. For each fixed $q$ choose the combination **before** these tests. For every $\eta>0$, require arbitrarily late $m$ such that for arbitrarily late $n$ all the inequalities
$$
 g_w(m,n)\le (C r_q^{-4/5})^2+\eta
$$
hold together. A single cofinal diagonal is insufficient. For example the scalar array $\mathbf1_{\{n>m\}}$ vanishes on the diagonal and its ordered limit is one.

[Eventually each raw pair is separated](TargetGenerationWords/Observed.lean), so the inner limit follows from the cutoff law and finite sums. The period limit then follows from the disjoint word law. Projection of the reflected pair needs only $\pi\sigma=1$ and the original star identity. By [nested](TargetGenerationWords/Nested.lean), the test implies the limiting bound by applying the frequently-bounded limit inequality twice and then removing $\eta$. Conversely each strict relaxation holds eventually in both stages, with the finite lists synchronized at each stage. This gives [equivalence](TargetGenerationWords/ErrorRows.lean) and independence of the section. It does not give a cutoff-uniform rate in $q$.

[Projected](TargetGenerationWords/Projected.lean) uses the same initial steps as [before_derivatives](../target_bare_differences_20270102/TargetBareDifferences/Regularity.lean), stopping at the periodic laws and the limits. The [original reference identity](TargetGenerationWords/Replace.lean) can be passed through the selected limits in separated slots. Since every raw label is a sum of a target and a bare label, the spanning test modulo null words then needs only bare labels. The [centered difference identity](../target_bare_differences_20270102/TargetBareDifferences/TestAction.lean) supplies the smeared derivative action. No assumption of smooth point kernels, general continuum rotations, momentum, or later Ward identities is used to derive `Approximated`. The hypothesis `MomentumOn` is needed separately when using `after_generation`.
