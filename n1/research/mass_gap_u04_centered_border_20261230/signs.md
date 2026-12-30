# Which centered observable is being bounded?

For fixed links and mass, [the original field definitions](../post100_actual_physical_source35_20261230/B7/contact-evaluator/LatticeGap/Fields.lean) use a free associative algebra of slot letters. Thus the statements below also distinguish two products before the Berezin functional is applied. All pairings are complex **bilinear**. Write $u,v$ for rows and $v^T$ for the plain transpose.

## Ordered correction

The [centered recursion](../post100_actual_physical_source35_20261230/B7/contact-evaluator/XuGap/ActualFilledCenteredNative948.lean) takes $P([])=1$ and
$$
P(u::l)=\mathrm{row}(u)P(l)+
\sum_{j=0}^{|l|-1}(-1)^j J(u,l_j)P(l\setminus j),
\qquad J(u,v)=-uCv^T .
$$
Deletion drops the indicated **position**, keeping the others in their original order. For instance $P([u,v])=\mathrm{row}(u)\mathrm{row}(v)-uCv^T$. Terms of different degrees are therefore present in the same read.

[Letters](WardContactLetters.lean) identifies the free algebra functional on all polynomials by its values on ordered letter lists. [Action](WardContactAction.lean) sends a letter to $i$ times right exterior multiplication by its unit row. After applying the operators to $1$, [Read](WardContactRead.lean) proves agreement with `LatticeGap.berezin`. Composition of right multiplications reverses a list. For even length $k$ its sign cancels $i^k$ because
$$ i^k(-1)^{k(k-1)/2}=1 .$$
For odd length the top read vanishes by parity on this even bulk space. This is equality of linear functionals. It imposes no commutation on the original free algebra.

[Packet](WardContactPacket.lean) now intertwines the literal recursion with the exterior packet of the earlier measured Ward argument. For multiple blocks the [separation theorem](../post100_actual_physical_source36_20261230/B7/ActualFilledCenteredSeparated948.lean) is used only with pairwise site separation. If two different blocks overlap their product can omit a cross contact. The single-block identity still applies to their explicitly **jointly** centered list.

## Positive mass check

Write $A=CZ$ and $\mathrm{cov}_B(u,v)=u(vB)^T=-uBv^T$ for skew $B$. At $m>0$ on a background with nonzero gauge density, [Inverse](WardContactInverse.lean) gives invertibility and skewness of the actual $A$. [Rules](WardContactRules.lean) translates the fine slot sum into $\mathrm{cov}_C$. The exterior deletion paired with the insertion above is $i\,\mathrm{remove}(uA^{-1})$. Moving it over the next insertion produces $\mathrm{cov}_{A^{-1}}$ and negates the remaining deletion. At the empty word it stops.

Consequently [positive_read](WardContactContractions.lean) gives, for **every** ordered list,
$$
 W_m(F)=\mathrm{vacuum}(U,m)\,
 \mathrm{pairs}\bigl(\mathrm{cov}_{A^{-1}+C},[F_i]_i\bigr).
$$
Here `pairs` deletes the head and each possible partner with the same zero-based alternating sign and uses $1$ on the empty list. For two rows the ordinary contraction is $uZ^{-1}Cv^T$ and the centered one is $u(Z^{-1}-I)Cv^T$. This also checks the sign at $m=1$, where every nonempty centered read is zero. The [next step](determinant.md) eliminates the inverse **before** taking $m$ to zero.
