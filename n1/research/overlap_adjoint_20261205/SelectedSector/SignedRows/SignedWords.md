# Square sums of the physical rows and the signed local expansion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap C17, C18 · U1.U03 and U1.U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4cf0507f82750db430b3c320d01e18d2680e3c7e).
Use [the one-pair calculation (1)–(11)](../GroupedPaths/CurvedTransfer.md), [rectangular (1)–(8)](../../overlap_occupied_determinant_dec24.md) and [the actual wave in integrand §1](../../overlap_occupied_integrand_dec24.md).

## 1. The two internal rows

Take the real inputs of the one-pair calculation. Allow the analytic wave $z$ of integrand §1 by multiplying **both** mixed blocks by $e^{z/2}$. Include $|z|$ in the left side of one-pair (1) and take the absolute upper bound there sufficiently small. The other projection and graph data here are fixed at their real values. Use the real spin line, and lift only free symbols scalar on color.

At rate $a$ in that calculation, a positive majorant of one matrix entry means the sum over its connected read terms of their suprema times $e^{a d}$, with $d$ the read length in fine steps. Form the matrix of these nonnegative numbers **before** taking any square sums. In particular $|W|_a$ below denotes this entrywise majorant for the expansion being used, with no factor from the end weights. On the physical fine slots the matrix $BKA_F$ and its complement have a single expansion each satisfying
$$
 \boxed{\displaystyle
 \sup_i\sum_{\substack{j\\\mathrm{fine\ slots}}}|BKA_F|_a(i,j)^2+
 \sup_j\sum_{\substack{i\\\mathrm{fine\ slots}}}|BKA_F|_a(i,j)^2
 \le C.}                                                            \tag{1}
$$
The complementary estimate follows by adding the identity. $C$ is independent of $L$, the accumulated width $M$, the periods and the wave on this disk. For comparison the sum of first powers can cost $CL$.

### Free inverse rows

Use the upper right block $\widehat A$ of one-pair (3) and its free version $\widehat A_0$. Write $Q$ for the lower left block of $\mathcal D_0^{-1}$, so
$$
 \widehat A_0 Q=1,\qquad Q\widehat A_0=\mathcal P_0.
$$
Here $Q$ is the free inverse into the projected source, in the auxiliary estimate with the two diagonal factors still present. The majorant of its direct lift has bounded weighted sums by one-pair §4. For every **fine** row and every **fine** column its ordinary Euclidean norm is at most $C/L$. This estimate includes the opposite coarse slots.

Indeed set $\tau=0$ on the fixed contour in one-pair §4.3. The second summand of (5) there has zero lower left block. At each fine offset, Parseval in the opposite offset gives for the high diagonal part, squared,
$$
 C L^{-4}\sum_{\substack{l\ne0\\\mathrm{aliases}}}(1+|l|)^{-2}
 \le C'L^{-4}\sum_{\substack{1\le k\le 2L\\
                     \mathrm{integer\ shells}}} k^3 k^{-2}
 \le C'' L^{-2}.
$$
The bounded complex offset phases sit outside the finite Fourier sum. Each correction in §4.2 there contributes at most $C(L^4 L^{-8}+L^{-4})$ to this square. At fixed lifted cell displacement $y$ take the Euclidean norm **after** contour extraction by the triangle inequality, obtaining $CL^{-1}e^{-c|y|_1}$. The exponential length price on that cell is at most $e^{CaL(1+|y|_1)}$. Taking $c_0$ small, the sum over all $y$ retains the bound, also when different lifts reach the same finite offset. Color entries in an adjoint transport cost at most one. This proves the claim for the positive majorant. The first length moment of each such row or column has Euclidean norm at most $C$, since the additional cost per cell is at most $CL(1+|y|_1)$. The same proof allows rate $2a$ in these free estimates.

### One expansion in both directions

Write $\mathcal V$ for the direct lift. Set
$$
 E=1-\widehat A\,\mathcal V(Q).
$$
The perturbation $\widehat A-\mathcal V(\widehat A_0)$ has both weighted sums bounded by $C(L^2\delta+\varepsilon+L\|B-1\|_a+|z|)$ by one-pair §5. The wave changes the two mixed blocks at cost at most $C|z|$ because each unperturbed mixed block has bounded weighted sums. Its continuation uses no conjugation of $z$. The product error for the direct lifts costs $C\delta L^2$ by their two first moments. Thus both weighted sums of $|E|_a$ are at most $1/2$ after reducing the cap.

For a fine target column $j$, the ordinary Euclidean norm of the column $|E|_a(\cdot,j)$ is at most
$$
 \frac C L\big(L^2\delta+\varepsilon+L\|B-1\|_a+|z|\big).           \tag{2}
$$
For the perturbation term apply weighted Schur to its nonnegative matrix and use the free column estimate. For the direct product error the entrywise bound is $C\delta$ times the matrix product of the two first-moment majorants at rate $2a$. Its left factor has operator norm at most $CL$, and the specified column of the right factor has Euclidean norm at most $C$. This proves (2).

For the inverse into the projected source use exactly
$$
 \mathcal P\,\mathcal V(Q)\sum_{\substack{m\ge0\\\mathrm{Neumann\ series}}} E^m .
                                                                    \tag{3}
$$
Indeed $\widehat A\mathcal P=\widehat A$. The dimensions agree by the real isomorphism at $z=0$. The majorant of the power sum has operator norm at most two by the weighted Schur estimate applied to $|E|_a$. A fine row before the powers has Euclidean norm at most $C/L$, since $\mathcal P$ acts there only through $P$, with bounded ordinary row sums. Right multiplication by the power sum preserves this estimate. For a fine column of (3), the constant term uses the free column estimate and bounded operator norm of the projection majorant. In every other term use (2) on the rightmost factor and sum the powers to its left. The same expansion therefore works for both directions.

Return to the original inverse by one-pair §3. Its fine–fine block has majorant with every row and column of Euclidean norm at most $C$. For the fine–coarse block each fine row has norm at most $C/\sqrt L$ and the operator norm of the majorant is at most $C\sqrt L$. The coarse row of $A_F$ is the actual $S$ on minus slots. Its majorant has operator norm at most $C/\sqrt L$ and each fine column has even its absolute sum bounded by $CL^{-5/2}$. These bounds and the identity plus row give (1) for $KA_F$. Multiplication by $B$ uses its bounded ordinary row sums on the left for a row estimate and its bounded majorant operator norm for a column estimate. All products above keep the paths and differences of the one-pair proof.

## 2. The wave scalar and both ends

The weighted inverse sums in (3) are bounded and the unscaled end estimates of one-pair §6 follow unchanged, including the graph error with $|z|$ added. In particular the sum at a fine slot for either open row is bounded by $CL^{-3/2}$. For the scalar write $\Delta=\widehat A(z)-\widehat A(0)$ and take the inverse at zero into $\operatorname{ran}\mathcal P$. Then
$$
 \log\lambda_z-\log\lambda_0
  =\sum_{\substack{m\ge1\\\mathrm{logarithm\ series}}}
       \frac{(-1)^{m-1}}{m}
       \operatorname{Tr}\big(\Delta\widehat A(0)^{-1}\big)^m .       \tag{4}
$$
The diagonal factors in one-pair (11) cancel in the ratio. The weighted sums of $\Delta$ cost at most $C|z|$. In the first $\Delta$ of each cyclic product separate its coarse target and its coarse source. In the first case root the trace at that target and in the second at that source by cyclicity of a rectangular product. Each summand now has a coarse root. The two weighted sums telescope on the closed walk. At any fixed coarse root the absolute price in (4) is at most
$$
 2\sum_{\substack{m\ge1\\\mathrm{logarithm\ series}}}
              (C|z|)^m/m\le 4C |z|,\qquad C|z|\le1/2 .
$$
Thus the wave logarithm costs $C|z|$ per coarse site, with no $L^4$ conversion. The logarithm at zero is still one-pair (11). The continuation has this branch and asserts positivity only on real data. No physical test already inserted receives a second wave factor.

## 3. Signed words

Use the ordered raw, inherited and comparison lists of [PhysicalArguments](../GroupedPaths/PhysicalArguments.lean). The centered raw letter uses $P_+J$ on creation and $P_-$ on removal. Inherited arguments use $1-P_1,P_1$ on the two signs with the indicated adjoint on the removal row. Comparisons use the two identity maps. Here $P_1$ is the independently repaired incoming projection. For this proof require bounded absolute sums in both directions for these argument matrices at rate $a$. They follow for the fixed spin matrices and the capped incoming band by one-pair §5. They hold also for the separated projection series of [integrand §2](../../overlap_occupied_integrand_dec24.md) at a common sufficiently small rate, by the grouped geometric bound there.

On the three disjoint lists let $c_{ij}$ denote the ordered pair reading. It is the sum of the creation–removal product with $BKA_F$ and the removal–creation product with $1-BKA_F$ in rectangular (7). Take the half difference on a list where antisymmetrization is prescribed. Use the mixed unordered entries only in their actual order, as in [ContinuedPair](../GroupedPaths/ContinuedPair.lean). The open matrix entries are $a_{iy}$ at coarse signed slot $y$. In this section $a_{iy}$ denotes an entry, distinct from the bare rate $a$.

The matrix of absolute majorants of $c$ has row and column Euclidean norms at most a constant $b$ independent of $L$. For a product with an argument on either side of (1) this uses its absolute row bound on the left and Schur bound on the right for a row estimate, interchanged for columns. The transposed order is therefore covered too. Adding the finitely many list blocks costs a constant. For the open majorant take the ordinary row sum bound $s=CL^{-3/2}$. Both conclusions hold for every subword whose occurrence keys are injective within the three lists. Repeated comparison letters must undergo the coordinate reduction of [regions §2](../../overlap_occupied_regions_dec24.md) first, with its original comparisons of signs, contacts and supports. No assumption of independence of the repeated reads enters this step.

### A bound on the complete coefficient

Here is a finite calculation for any ordered list of $n$ occurrences with
$$
 \sup_i\sum_{\substack{j\\\mathrm{occurrences}}}|c_{ij}|^2\le b^2,
 \qquad
 \sup_i\sum_{\substack{y\\\mathrm{coarse\ signed\ slots}}}|a_{iy}|\le s.
$$
Use the exterior space of occurrences with the ordered monomials orthonormal. At $i$ let creation by its unit vector act together with contraction by the linear functional having entries $c_{ij}$. Call this sum $D_i$. Creation inserts a missing label with the sign from ordering it. Its adjoint deletes that label with the identical sign. Thus the anticommutator of a creation and a deletion is the identity at the same label and zero otherwise, and the creations mutually anticommute, as do the deletions. In particular
$$
 \|D_i v\|^2+\|D_i^\dagger v\|^2
      =\Big(1+\sum_{\substack{j\\\mathrm{occurrences}}}|c_{ij}|^2\Big)\|v\|^2 .
$$
The recursion from the right on the unit vacuum gives the [ordered Wick state](../GroupedPaths/WordMatrices.lean) prior to the open transfer. Indeed contraction through the ordered surviving list chooses its $k$th member with sign $(-1)^{k-1}$. No skew relation between the two ordered entries is needed. For its coefficients $v_I$ on ordered subsets $I$,
$$
 \sum_{\substack{I\\\mathrm{occurrence\ subsets}}}|v_I|^2
           \le (1+b^2)^n .
$$
Transfer the survivors by the original open matrix, using the signed exterior product. In the sum of absolute coefficients with weight $h$ per surviving slot, a coordinate monomial $I$ costs at most $(hs)^{|I|}$ by expansion. Colliding outputs vanish. Consequently for the complete unscaled output $W$,
$$
 \begin{aligned}
 \sum_{\substack{Y\\\mathrm{exterior\ outputs}}}h^{|Y|}|W_Y|
 &\le \sum_{\substack{I\\\mathrm{occurrence\ subsets}}}|v_I|(hs)^{|I|}\\
 &\le (1+b^2)^{n/2}
   \left(\sum_{\substack{I\\\mathrm{occurrence\ subsets}}}
                   (hs)^{2|I|}\right)^{1/2}
   =\big((1+b^2)(1+h^2s^2)\big)^{n/2}.                              \tag{5}
 \end{aligned}
$$
This argument sums the actual signs before charging the open images.

### Keeping locality through the signed sum

Each matrix entry is already a sum of grouped read terms, of lengths $d\ge0$. Choose the integer $k=\lfloor ad\rfloor$ for such a term. For a vector of integers $k_i\ge0$ on the word use in row $i$ only the open terms in class $k_i$, and for a contraction $(i,j)$ use zero unless $k_i=k_j$, then only that class. Every term of the fully expanded Wick formula occurs for exactly one vector. A pair uses both of its slots once and an open term uses one. Replace the retained open rows by $e^{k_i/2}$ times those rows and the retained pairs by $e^{(k_i+k_j)/2}$ times those pairs. Their bounds are still $s,b$ by the exponential prices. In returning to the actual coefficient multiply by
$$
                  \exp\left(-\tfrac12
                    \sum_{\substack{i\\\mathrm{occurrences}}} k_i\right).
$$
This argument uses absolute convergence of every entry series and finitely many ordered pairings at fixed word. The regrouping changes neither the ordered mixed rows nor the values.

For local expansions one must also bound the **sum of the suprema** over fields, taken separately at each exterior output. In (5) use $\sup |v_I|\le(1+b^2)^{n/2}$ for each $I$ before applying the entrywise open majorants and summing the outputs. The bound at fixed vector of classes is therefore
$$
  \exp\left(-\tfrac12\sum_{\substack{i\\\mathrm{occurrences}}} k_i\right)
               (1+b^2)^{n/2}(1+hs)^n .
$$
Charge an additional $e^{k_i/4}$ at each slot. Summation gives at most
$$
 \left(\frac{\sqrt{1+b^2}(1+hs)}{1-e^{-1/4}}\right)^n .             \tag{6}
$$
In particular, at $h=L^{3/2}$ the cost per letter is bounded by an absolute constant. In units of the input weight $h$ it is at most $C L^{-3/2}$ for **all** $h\ge L^{3/2}$. This $h$ is the exterior coefficient weight of regions §2. There is no change of a field or of the wave.

For fixed $k_i$ all the reads at that slot lie in the ball of radius $(1+k_i)/a$ about it in fine units, including the opposite endpoint. A pair between disjoint such balls is impossible. Slots with a common open output also have intersecting balls. The original signed expansion on disconnected groups of balls factors in the exterior algebra after putting the groups in order, with the sign of that permutation. Indeed every contraction is internal to a group. Exchanging adjacent letters from distinct groups changes the sign because neither order has a cross contraction. The same argument applies with any further dependence already included in their base supports. This is a statement about the polynomial before gauge integration.

### Large supports

Charging a whole ball of unbounded radius in a connected ball cover can cost its four-dimensional volume. To use (6) with [the component norm](../../overlap_occupied_components_dec24.md) retain individual long paths as follows. Choose the integer $k_*$ so that $L e^{-k_*/2}\le1$, for example $\lceil 2\log(2L)\rceil$. Designate the classes $k\ge k_*$ long. In each matching keep the exact disjoint long pairs and exact long opens, with all their original read paths. On the remaining word sum just the short classes by (6).

To check the sign, contract the specified long pairs first in any fixed order. Moving a pair together and deleting it costs the sign of the number of intervening remaining occurrences. Interchanging two pair blocks is even, so the product with the remaining pairing sign is the original sign. Move the specified long open letters to the front in their original relative order. They have no other contraction in this selection. A transposition past any unselected letter has sign minus, including a letter that will later be paired. This leaves the short signed calculation in its original order. The specified long output factors multiply in the exterior algebra, which can only decrease the weighted absolute coefficient bound through collisions and addition.

Use the absolute **first-power** budget $CL$ for pair rows at rate $a$ from one-pair (2) and the argument sums above. Retain $e^{ad/2}$ on each specified long path. The whole sum for a sending slot, over all possible partners and long terms, is bounded by $CL e^{-k_*/2}\le C$. A long open costs at most $hs e^{-k_*/2}$. Charge a pair at its earlier endpoint only. For each subset of sending and long open slots one can sum independently over these choices and discard violations of the disjointness constraints in the positive upper bound. The remaining short-word cost per slot can be increased to a number $D\ge1$ equal to the maximum of one and the base in (6). Pay $D$ also at a receiving slot. Thus the total is bounded by
$$
           \big(D+(CL+hs)e^{-k_*/2}\big)^n .                         \tag{7}
$$
The possible partner is a complete slot key, with multiplicity controlled by injectivity. A receiver is determined by that choice. This proves the same $CL^{-3/2}$ bound in input units with connected long paths retained.

For the short classes the radius $k_*/a$ is fixed after the scale parameters are fixed. At sufficiently large coupling it fits in a single ball of the prescribed cover at each occurrence, allowing any fixed stencil needed at that scale. A cover penalty with exponent fixed in advance then costs a constant per occurrence. For a long connected read of length $d$, divide its walk into pieces of at most a fixed fraction of the cover radius in fine units. A connected read tree may be traversed twice. Thus its additional number of balls is bounded by $C(1+d/R)$ at cover radius $R$ in fine units, with absolute $C$. For a fixed requested exponent take $R$ sufficiently large that the term proportional to $d/R$ costs at most $ad/4$ in the exponent. These statements concern the paths of the kernels. Selection windows, frozen tests and any other reads of the underlying repaired inputs must still be included, as in regions §3. In particular a ball that includes a failed test cannot be declared regular using this bound.

## 4. One integrated component

Use one [realized owner product](../GroupedPaths/RealizedOwners.lean) and the [selected Gaussian data](../GroupedPaths/SelectedGaussian.lean) on a common chart. The exterior word in the following calculation is the original scaled table, i.e. the unscaled output at $Y$ multiplied by $h^{|Y|-n}$ for an input of degree $n$. This follows termwise since $2\#\mathrm{pairs}=n-|Y|$. For the countable input family use the original coefficients $a_i$ of [IntegratedNative](../GroupedPaths/IntegratedNative.lean), and degree $n_i$. At $h\ge L^{3/2}$ it suffices that at every point of the chart
$$
 \sup_{F\ \mathrm{finite}}
 \sum_{\substack{i\in F\\\mathrm{input\ words}}}
       |a_i|\left(\frac{\sqrt{(1+b^2)(1+h^2s^2)}}h\right)^{n_i}
 \le B_0 .                                                        \tag{8}
$$
The factor here is at most $C L^{-3/2}$. The proof uses (5) pointwise. If taking suprema of individual coefficients or retaining their support classes first, use (6) or (7) divided by $h$ per slot and the corresponding majorants of $a_i$.

For clarity take a finite subfamily first. By (5) the sum of absolute values of all exterior outputs is bounded by (8). In [selected_on](../GroupedPaths/ChartPayload.lean) this gives the pointwise majorant
$$
 \mathrm{ownerProduct}\ B_0\
    \prod_{\substack{g\\\mathrm{ratio\ labels}}}\mathrm{ratioPrice}_g\
          \mathrm{scorePrice}
$$
on the chart and zero outside. Apply the selected Gaussian estimate, with its same precision, covariance, event injection, score and original complex normalization. The monotone limit of the sums of absolute contributions over input words and exterior outputs has the identical bound on its integral. Thus the signed sum and the clipped integral commute. The resulting upper bound for both the integrated absolute coefficient sum and the sum of norms of the integrals is exactly `integralPrice` at `ownerProduct` times $B_0$ in its last argument. Measurability of the coefficient and field entries and the selected events is required as in that application. The CAR estimate does not require the algebraic small-chart parameter $t$ of [ChartScale](../GroupedPaths/ChartScale.lean).

This result estimates the occupied word at a supplied compatible pair, including on the clipped reference pairs of [repair (2)](../../overlap_occupied_repair_dec24.md) when (1) of the one-pair calculation holds. It leaves the scalar factors outside the word, the physical input coefficient budget, actual owner energy and likelihood bounds, differentiated joint history and summation over all selected components to be controlled on the original law.
