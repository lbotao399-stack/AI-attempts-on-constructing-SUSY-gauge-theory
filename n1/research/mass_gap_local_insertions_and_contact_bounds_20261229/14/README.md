# Distinct physical bilinears at a common cutoff

**Result.** For the centered term in which two local equations hit different bilinears, the near and far sums each have retained variation $O_\epsilon(a^{4/5-\epsilon})$ **uniformly over all periodic box radii**. The two physical supports may overlap. The proof reduces a nonseparable box to changes of the two permitted deterministic row weights. It also gives bounds for specified raw auxiliary assignments. These statements concern labeled summands of the original product. They leave its other contact assignments and its renormalized coincident-product prescription in place.

The Lean entry point is [Sprint14Distinct.lean](../XuGap/Sprint14Distinct.lean). All modules use the namespace `XuGap.Sprint14`. The proofs are conditional on the analytic estimates identified below. They require no SUSY library axioms. [SOURCES.tsv](SOURCES.tsv) gives paths, Git objects, file digests and exact lines at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. Names in brackets refer to its keys. The last four rows are local leads. The published inputs control the argument.

## 1. The physical coefficient and the analytic inputs

Fix the selected massless adjoint Majorana overlap trajectory, original combined equation correction, antiperiodic spin lifts, period $d$, observing layer $t$, physical reference vectors, bounded profiles and a finite list of labels. Put $a=a_N$, $0<a\le1$, $n=d/a\in\mathbb N_{>0}$. The norm throughout is
$$
  \|T\|_V=\mathcal Z^{-1}\int \|T(h)\|_{\mathcal H_t}\,d\mu(h).
$$
Here $h$ includes the actual links and all draws, $\mu$ is their original positive measure, $\mathcal H_t$ is the whole exterior coefficient Hilbert space and $\mathcal Z$ is the same positive vacuum normalization throughout. In Lean take $V=L^1(d\mu/\mathcal Z;\mathcal H_t)$ for the centered estimates. In integral statements the measure argument already includes the division. The original undivided minors remain inside the vector, including on singular components. We use no inverse sampled vacuum and no separate copies of the gauge history. Measurability and integrability hold for the finite retained coefficients under the cited inputs. Null exceptional frames use their held values.

The inputs have the following precise roles.

* [Bilinear, Words, Joint, Contacts] give the physical field and ordered polynomial shift. Put $K=C^{-1}$ for the charge inverse. The two distinct commuting square-zero field labels have
  $w_i(x)=a f_i(ax)B_N(v_i)$, where $B_N(v)=\sum_\lambda(\mathsf Z_N v)_\lambda B_\lambda$ is skew with color identity. The two odd Eq labels have rows $F_j(x)=a^{3/2} b_j(ax)e_{\alpha_j}^T\otimes h_{k_j}(x)^T$ before $D$. Here $h$ in a row denotes a unit spatial frame column [Frame, Moments, Unit]. The prescribed spin lift signs stay in the weights. The physical and spin normalization comes from these formulas alone.
* [Local (2), LocalRead (1)] allow bounded deterministic site weights on each local row, the original bounded Borel equivariant stencils and fixed unscaled centered coordinates without separation. In the displayed norm the costs, up to arbitrarily small power losses, are $a^{4/5}$ for two ordinary rows of site weight $a^{5/2}$, $a^{9/5}$ for one, and $a^{4/5}$ for zero with at least one local output multiplication. LocalRead allows finitely many such multiplications outside the centered word. Each is $F K B_t^T\zeta$ for an actual local row $F$. Here the multiplier and the occupied word use the same output variable. For $l=0$ the proof omits an occupied line in that exterior algebra. We use a separate estimate for any prescribed raw incidence on an independent copy. The optional single separated linear insertion has the additional cost $(a_0/a)^{6/5}$ with its specified truncation. The proof uses LocalRead lines 278–286 and 478–499. Its further single-coordinate separation improvement is unused.
* [Paired (1)] with no current rows and empty $D$ bounds each fixed ordered coordinate pair by $O_\epsilon(a^{-\epsilon})$ with bounded history multipliers. The sites may coincide. [Retained (7)] gives the **column** bound $\sup_i\sum_j |(B_t)_{ji}|\le C_{t,\epsilon}a^{5/2-\epsilon}$ for each actual history. The index $i$ is fine and $j$ is a retained component. Fixed spin/color sums cost constants. The wave factor is subpower by Retained lines 426–432.
* [Bilinear (1)] bounds each physical spin coefficient by $C_\lambda\exp(C_\lambda y^\lambda)$, with $y=O(1+\log(1/a))$. Taking $0<\lambda<1$ gives $O_\epsilon(a^{-\epsilon})$ for any $\epsilon>0$ by dividing the logarithm by $\log(1/a)$. Allocate a requested loss among the finitely many such factors, analytic estimates and, where used, the box estimate. Constants may depend on all fixed data and the loss.

## 2. Ordered split and proper sublists

Set the elementary ordinary source to zero. In [Bilinear (6)–(7)] the shift is $e+q$ with $e=K F^T\xi$ and $q=K B_t^T\zeta_{\rm r}$. The centered auxiliary source contributes only to the remaining argument. First set $q=0$. Write
$$
 L_i=e^T w_i\psi=\xi_1\ell_{i1}+\xi_2\ell_{i2},\qquad
 r_i=[\xi_1\xi_2]\tfrac12 e^T w_i e .
$$
With $B_i=\psi^T w_i\psi/2$, the assignments of the two equation letters to the fields give
$$
 r_1 B_2+r_2 B_1+S,\qquad S=\ell_{12}\ell_{21}-\ell_{11}\ell_{22}.
$$
The direct assignment crosses one odd slot. The exchange crosses it and then restores source order. [Sprint14Shift](../XuGap/Sprint14Shift.lean) proves this with the actual noncommuting order. Both labels have been consumed, so no incidence in the prefactor may use either again. The two-field translation follows by taking the two disjoint pairs of left derivatives of Joint (3) at fixed links. The field-to-centered-word convention of Words (3) is applied once. In a coincident product this selects the direct assignments of the two genuine births before any further composite subtractions.

Each $r_i$ multiplies the original complementary coefficient. Its same-site weight is $a^4$ and its spin kernel is $K^TB_N(v_i)K$ [Hits (2)–(3)]. For unit frames the two color columns have inner product $\delta_{k_1 k_2}$ off the original null set. In particular a same-frame axial contact can have a nonzero limit [Unit]. Each sublist subtraction is invertible by $1\pm t$ for its even square-zero monomial $t$. Cross products involving both subtractions repeat an Eq label and vanish. The estimate of $S$ never discards the prescribed scalar contributions.

For a check on the remaining polynomial take equal physical directions and sum the three equal-frame choices on $x=y$. Completeness contracts the two colors. For $U=K^T B_N(v)$, the direct-minus-exchange minor is
$M_{ij}=U_{\alpha i}U_{\beta j}-U_{\beta i}U_{\alpha j}$.
The surviving ordered coefficient is $M_{ji}-M_{ij}$. For distinct $\alpha,\beta$, pairing $M$ against the two corresponding columns of a right inverse of $U$ gives one. Hence at least one such antisymmetrized component is nonzero [Sprint14Frame](../XuGap/Sprint14Frame.lean). Choose the axial basis vector $v_\mu$ and a sufficiently large selected fixed period. On the further selection of Bilinear Proposition 3, $K^TB_N(v_\mu)$ has an invertible limit and hence is invertible at all sufficiently late cutoffs. This tests the polynomial at a full-rank site with nonzero profile product. Integration may still give zero.

## 3. Centered near and far sums

In each assignment the two local rows are exactly
$$
 \ell_{ij}=a^{5/2}\sum_{x,c} f_i(ax)b_j(ax)h_{k_j}^c(x)
        (e_{\alpha_j}^T K^T B_N(v_i))\psi_x^c.
$$
Thus each term is a pair of original ordinary rows. For each fixed pair of spin components retain the color columns and deterministic profiles inside the local sums. The hypothesis `Rows F L` means
$$
 \left\|\sum_{x,y} u(x)v(y) F(x,y)\right\|_V\le L
 \quad (|u|,|v|\le1).
$$
Here $F$ includes $a^5$. This is exactly the two-row input with the extra bounded real weights $u,v$ [LocalRead lines 68–79,143–149]. It places no absolute values inside either sum. For each assignment [spinRows](../XuGap/Sprint14Registration.lean) extracts the two complex spin rows. Sixteen terms with row components bounded by $K_0 a^{-\epsilon}$ change $C a^{4/5-\eta}$ to $16 K_0^2 C a^{4/5-\eta-2\epsilon}$. Any reduction of a direction by $a^\gamma$ has the inverse cost $a^{-\gamma}$ on restoration [restoreRows](../XuGap/Sprint14OpenSlots.lean).

**Direct count.** Use the closed periodic sup-distance box of radius $R$ in fine units. [Sprint14Torus](../XuGap/Sprint14Torus.lean) codes its displacements into four integers in $[0,2R]$, including seam crossings. Each point has at most $(2R+1)^4$ neighbors, and the first site has precisely $d^4 a^{-4}$ choices. Hence Paired bounds the near sum by $2Pd^4a^{1-\eta}(2R+1)^4$ after both assignments and finite losses. For $R=\lfloor a^{3/4+\delta}/a\rfloor$, $0<\delta\le1/4$, this is at most $162Pd^4a^{4\delta-\eta}$. The complement equals the signed total minus the near sum as vectors. At $\delta=1/5$ both bounds have exponent $4/5-\eta$ [balancedSplit](../XuGap/Sprint14Centered.lean). This proof also works for smaller near sets with the same count and the corresponding signed complement.

**All radii.** The following argument uses just `Rows`. It eliminates the power cost of the displacement count for large boxes.

1. For predicates $p(x),q(y)$, average an unchanged test and a test with a sign flip on each false predicate. The resulting test keeps exactly the pairs where the two predicates agree. The triangle inequality preserves $L$. Applying this successively to all values of a finite tag gives $[f(x)=g(y)]$ at unit cost. This is an algebraic projection on the same vector [agreeingBit, sameTag](../XuGap/Sprint14Masks.lean).
2. On nonnegative $k$-bit integers the strict order indicator costs $kL$. Compare the quotients by two recursively. For equal quotients keep the rectangle with first remainder zero and second remainder one. These two cases are disjoint and the second costs $L$.
3. Put $k=1+\lfloor\log_2(2n)\rfloor$. If $2R<n$, the periodic condition on one coordinate $i,j$ equals
   $$
   [i<j+R+1]-[i+R<j]+[i+n<j+R+1]+1-[i+R<j+n].
   $$
   The last two contributions restore the wrapped intervals. All arguments are at most $2n$. If $2R\ge n$ every pair qualifies. Each axis therefore costs at most $1+4k$ and preserves the row test for the next axis [Sprint14AllRadii](../XuGap/Sprint14AllRadii.lean).
4. For $A=1+4k$, near costs $A^4L$ and far costs $(1+A^4)L$. The inequality $\log x\le x^{\rho/4}/(\rho/4)$ and $n=d/a$ absorb $A^4$ at any loss $\rho>0$ [Sprint14Uniform](../XuGap/Sprint14Uniform.lean). The final `distinctCentered` has exponent $4/5-\eta-2\epsilon-\rho$ simultaneously for all $R$. This includes $R=0$, fixed physical widths and cutoff-dependent radii. The conclusion is a norm of the signed far sum. It gives no bound on the sum of norms of all far pairs. The radius is deterministic and may depend on the cutoff. The supremum over radii is outside the history integral.

## 4. Raw assignments with the actual retained map

With $z=B_t^T(\zeta_{\rm r}+\zeta_{\rm c})$ in the occupied polynomial, use $B_t^T\zeta'_{\rm r}$ in the direct shift. Identify the primed copy with its own species after expansion. Two occurrences of the same generator vanish in one exterior copy or after their identification. Equal indices in different species remain distinct. The estimates allow an arbitrarily small exponent loss. The Lean proofs keep the individual losses.

**One field, one Eq and one raw hit.** Skew transpose and odd interchange give $q^Tw_i e=e^T w_iq$. They cancel the factor $1/2$ in the mixed part. With $W_i=f_i B_N(v_i)$ block diagonal, the coefficient in Eq-before-raw order is
$$
   a\,\xi^T(FK^TW_i)K B_t^T\zeta_{\rm r}.
$$
The matrix identity is `rawRegister`. The new row $FK^TW_i$ still has weight $a^{3/2}$, the same local frame and bounded profile product, after extracting finitely many numerical spin entries. For the grouped raw-only output after identification, LocalRead at $l=0$ gives $9/5$ including the extra $a$, and $3/5$ with its single permitted separated linear row. For a specified independent raw component, Retained (7) gives $\|FK^TW_iK B_t^T\|=O_\star(1)$. With only fixed centered coordinates, Paired (1) thus gives $O_\star(a)$ for this mixed coefficient. With the whole linear row of Probes (2) or its ordinary Surface counterpart, pointwise domination gives $O_\star(1)$. The stronger joint estimates use (E).

**Different fields, one Eq and one raw hit.** For each fixed fine slot $y$ of the raw field, leave the local sum intact. Its ordinary row with one prescribed coordinate has the LocalRead cost $a^{9/5-\eta}$. Any deterministic real mask $m(y,x)$ of modulus at most one is allowed here because for this fixed $y$ it just changes the row weight at $x$. Multiply inside the same integral by $a(B_t)_{jy}$, with fixed output $j$. Spin coefficients and the raw profile can be included in the fixed-coordinate vector. The column estimate controls this entry pointwise in the same history. Summing the fine root gives
$$
  d^4 a^{-4}\, a\, K_1 a^{5/2-\epsilon}\, L a^{9/5-\eta}
  =d^4K_1L a^{13/10-\epsilon-\eta}.
$$
[Sprint14Raw](../XuGap/Sprint14Raw.lean) proves the integral estimate, including integrability, and the column-to-entry implication. It does not use an $\ell^1$ bound on a fixed output row. For example, a one-output matrix with every entry $a^{5/2}$ has column sum $a^{5/2}$ and row sum $d^4a^{-3/2}$, with row $\ell^2$ norm $d^2 a^{1/2}$ [columnControl]. Thus even that operator bound would not remove the volume cost by transposition. This example tests the inference only.

With the single permitted separated linear insertion the factor is exactly $(a_0/a)^{6/5}$. The remaining power is $1/10-\epsilon-\eta$ [distinctRawWard]. Its separation and rapid truncation error are those of LocalRead. Without that insertion, direct counting also gives $1+4\delta-\epsilon-\eta$ on the near box [mixedNear](../XuGap/Sprint14RawNear.lean). Each pair has the two physical factors $a^{5/2}$ and $a$ and the column factor $a^{5/2-\epsilon}$, hence $6-\epsilon-\eta$ before counting. In particular the near power is $9/5$ at $\delta=1/5$. Neither calculation makes the raw column into a local stencil.

**Both equations already assigned to distinct fields.** The two remaining slots are centered letters $x,y$ or raw multiplications $r,s$ in the same order. Before the independent external half forms, the new terms are
$(x+r)(y+s)-xy=ry-sx+rs$.
Each multiplication includes the extra $a$ above. For each single replacement the intact ordinary row and the pointwise multiplier bound give $14/5$. For two independent replacements the pointwise bound gives $2$, uniformly in the two deterministic row weights. The same box argument therefore gives a common joint power $2$ up to arbitrary losses. The stronger common power $14/5$ in extraRadii requires the two double-replacement row bounds, supplied by LocalRead for grouped multiplication on one output or by (E) for independent slots.

**Two raw hits on a field with one further unhit physical field.** The two raw columns share a fine site. After finite spin expansion their contraction has the bound $a\,(d/a)^4(K_1 a^{5/2-\epsilon})^2=d^4 K_1^2 a^{2-2\epsilon}$. The bounded profile can be absorbed into a column and numerical spin factors extracted. An untouched genuine field costs another $a(d/a)^4$ after expanding its own site into two prescribed centered coordinates. With a local single hit on a third field, LocalRead still gives $9/5$. Thus the combined power is $2-3+9/5=4/5$ [rrBound, untouched](../XuGap/Sprint14RawPair.lean). Replacing that ordinary hit by a mixed Eq/raw coefficient gives $2-3+1=0$ by pointwise domination alone. Restoring $4/5$ here requires a genuine grouped multiplication in the same output algebra or the independent estimate (E). These conclusions apply to the listed assignments with the original order, for instance on mutually separated physical supports. A single mixed double hit alone does not cover the $a^{-3}$ price of an untouched field.

**External half forms.** In Joint (3) the remaining terms $z_{\rm c}^T K z_{\rm r}+z_{\rm r}^T K z_{\rm r}/2$ carry no physical field factor. The same two-column count, with $K$ site-local, bounds their coefficients by $O_\epsilon(a^{1-\epsilon})$. Fixed exterior dimension makes their exponential a finite polynomial with uniformly bounded multiplication norm. This last passage and the physical identification of the Lean inputs are analytic arguments. Lean treats the indicated contractions and the ordered sums before this external factor. No consumed Eq label can be used again in a mixed prefactor.

## 5. Boundary and replay

[Hits, Measured, Grouped, RawJoint] already address separated physical lists with additional prescriptions. In particular RawJoint (2) concerns a comparison of whole expressions with support margins. The present conclusion isolates individual occurrences, permits overlapping sites in the split estimates and bounds near and far before any history projection. [Auxiliary (1)] alone does not provide the extra Eq roster. The estimates do not supply contact compatibility for the full historical product, arbitrary extra physical spectators, individual Ward and anomaly limits, or uniformity as $d,t$ or the label list grow. [Score, Catalog, Map] retain those separate questions. This is no change of grade.


## 6. Why the two exterior variables matter

Joint (3), RawJoint 62–84, 163–179 and Transport 89–131 specify the following three successive operations. Write $T$ for the remaining centered polynomial and $e=FK^TW_i K B_t^T$ with the additional physical factor $a$ left outside. Here $K=C^{-1}$ and $W_i=f_i B_N(v_i)$. Before identification the factor is
$$
 (e\zeta'_{\rm r})T(\zeta_{\rm r}+\zeta_{\rm c}).
$$
Identification within each species gives $(e\zeta_{\rm r})T(\zeta_{\rm r}+\zeta_{\rm c})$. Substituting the sum into the expression estimated by LocalRead 81–103, 151–228 gives
$$
 (e(\zeta_{\rm r}+\zeta_{\rm c}))T(\zeta_{\rm r}+\zeta_{\rm c}).
$$
In the latter proof the line occupied by the multiplier is omitted from a complete-line sum, giving $\|e\|^2 P_0(A)$ at LocalRead 209–226. A fresh external variable does not force that omission. A bounded identification map need only be bounded in the forward direction.

**Counterexample.** In four exterior generators let $T(z)=z_1z_2z_3z_4$ and let $ez=z_1$. The ordinary product is zero. The mixed product contains $r_1 c_1 c_2 c_3 c_4$ with coefficient one. For multipliers $z_1,z_2$ the mixed coefficient of $r_1r_2c_1c_2c_3c_4$ is again one. Adding a scalar $\tau$ to $T$ makes the ordinary product norm $|\tau|$ while these coefficients stay one. Even a nonzero empty coefficient cannot provide a uniform reverse inequality. Setting $\zeta_{\rm c}=0$ **after** the prescribed identification recovers the ordinary wedge for the grouped raw-only polynomial. Splitting that wedge into its individual origins can again undo a cancellation.

This distinction matters specifically in Sprint14Raw 90–102 and Sprint14Distinct 60–69 (the integral hypothesis $h$), Sprint14OpenSlots 49–83 (the two double-replacement row hypotheses $hd,hd'$), and Sprint14RawPair 42–51 (the remaining local norm $hL$). The algebra, integration and exponent conversions are valid given those hypotheses. Sprint14Distinct 18–31 and 42–58 use different hypotheses verified in §2.

### Direct bounds and thresholds

For one component, JV (7) gives $\sup_{j,i}|B_{ji}|=O_\star(a^{5/2})$ and $\|B_t\|=O_\star(a^{1/2})$. Hence $\|e\|=O_\star(1)$, either from $\|F\|_2=O_\star(a^{-1/2})$ or from $a^{-4+3/2+5/2}=1$ per component. At fixed output dimension both the pullback by the species sum and exterior multiplication cost bounded constants apart from the multiplier norm. Apply Paired (1) with just fixed microscopic coordinates, or LocalRead with the remaining ordinary row. The following powers precede arbitrarily small losses. The joint column uses only these direct estimates.

|Labeled contribution|Joint power directly available|Power with the extra estimate or a genuine grouped same-output wedge|
|---|---:|---:|
|One Eq and one raw hit on the same field, fixed coordinates|$1$|$9/5$|
|Same, with the permitted separated linear insertion|$0$ for the complete listed row, $-1/5$ from the weaker normalized bound|$3/5$|
|Both Eq assigned, one of the two open letters replaced|$1+9/5=14/5$|$14/5$|
|Both open letters replaced|$2$|$14/5$|
|Two raw hits, one untouched field, one ordinary local hit|$2-3+9/5=4/5$|$4/5$|
|Same with the last hit replaced by a mixed Eq/raw multiplier|$2-3+1=0$|$4/5$|

For the original $U$ in Probes 72–139, (2) with a fixed coordinate list gives $\mathcal I\|T_U\|=O_\star(M)$. Surface 88–105, 206–220 and 430–449 give the same for its **ordinary** linear row on restoring the whole smooth root sum. Thus pointwise domination of the independent multiplier gives $O_\star(aM)=O_\star(1)$. This does not replace a differentiated indicator by that row when other coefficients read its differentiated bond. For the weaker $U/M^{6/5}$ positive reading below, the corresponding direct cost is $a^{1-6/5}$. Exponent zero with a subpower loss supplies no decay. No improvement for an arbitrary additional spectator is implicit. With an independent multiplier gain $a^g$, the single mixed term has power $1+g$, its separated version $g-1/5$, the double replacement at least $2+g$ and the last row $g$. On the $M^{6/5}$ budget, $g>1/5$ suffices for separated decay and $g\ge4/5$ restores every displayed target. Only one multiplier needs this gain.

Here the optional extra estimate (E) on a specified exterior component is
$$\mathcal I(|e_k|^2p)=O_\star(a^{8/5}).$$
The elementary reading with a grouped multiplication does not give this independent estimate. The Lean implications concerning the stronger powers require their stated input bounds on the specified variables. In particular, for the double incidence one must supply both double-replacement bounds before using the stronger estimate. The different-field Eq/raw estimate above needs no such identification.
