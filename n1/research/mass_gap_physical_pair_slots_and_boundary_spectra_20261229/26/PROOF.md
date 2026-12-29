# Finite proof and source guide

## 1. Fix the projection before counting

Throughout, a letter denotes both a subspace and its orthogonal projector when applied to a vector. Write Q = I − P, with P the physical plus space. For the occupied projection F set

$$
 D_F=PF+Q(I-F),\qquad Z_F=P\cap F^\perp,\qquad M_F=Q\cap F.
$$

All comparisons use one counting Hilbert space. The pointwise identity in `band_binding` follows by expanding the reflection of $Fx-Qx$. The half-sum of the identity and the ordered product of the two reflections gives the same operator by `reflection_overlap`. Thus the order is the one in Twisted Band (2), BothTrials.band_action and NativeGWIndex947.nativeHalf. The transported stencil itself need not be an orthogonal projection.

By orthogonal splitting, $\|D_Fx\|=\|Fx-Qx\|$ and
$$
 \|D_Fx\|^2=\|FPx\|^2+\|(I-F)Qx\|^2.
$$
Hence the full kernel is $Z_F\oplus M_F$. Rank-nullity for the projection from F to P gives
$\dim Z_F+\dim F=\dim M_F+\dim P$.
The index and the kernel split also occur in NativeGWIndex947. The additional feature of [PairedGap](../XuGap/Sprint26PairedGap.lean) is the exact constant with a possible nonzero minus kernel.

Suppose $0<c\le1$ and $\|(I-F)w\|\ge c\|w\|$ for $w\in Q\ominus M_F$. Put $s=\sqrt{1-c^2}$. The projection from this tested space into F is bounded above by s. Its adjoint has the same bound. On $F\ominus M_F$ the adjoint is exactly Q, so P is bounded below by c there. Its image is $P\ominus Z_F$. If $u=Pv$ with $v\in F\ominus M_F$, then
$$
 \|u\|^2=|\langle Fu,v\rangle|\le\|Fu\|\|v\|\le\|Fu\|\|u\|/c.
$$
This proves the paired lower bound and, by the energy identity, the full reduced bound. Unit singular directions cause no exception. With $M_F=0$ this recovers the full opposite-to-preferred estimate, also available spectrally in NativeGWPreferredGap947. The proof applies directly to subspaces and extends to the reduced minus test.

## 2. One graph, one sharp angle

Take $C=(I-H)G_0H$ and $F=\operatorname{ran}(H+C)$. The H projection inverts the graph parametrization, independently of slope. The occupied displacement and its graph must refer to the same configuration and frame. The term $I+C^*C$ is the Gram on occupied inputs, distinct from the zero-mode Gram below.

For any $b\ge0$ let $t=(1+b^2)^{-1/2}$ and $d=bt$. The squared distance ratio of $x+Cx$ to H is $\|Cx\|^2/(\|x\|^2+\|Cx\|^2)$ for nonzero $x\in H$. Thus the directed excess is at most d exactly when $\|C|_H\|\le b$. Equal rank allows reversal. In detail, projection onto H has lower bound t on F and is onto. The same Cauchy argument as above gives this lower bound in the reverse direction. The squared norm of $(F-H)y$ is the sum of the squared norms of the two orthogonal cross terms $F(I-H)y$ and $(I-F)Hy$. This proves the two-sided operator test in [graph_chord_iff](../XuGap/Sprint26GraphAngle.lean#L99). It carries no weighted row conclusion.

Assume the old opposite test holds on **all** Q with constant c. For $w\in Q$ split it into its H and orthogonal components. On the latter $I-F$ has floor t. On H it has ceiling d. The reverse triangle inequality gives
$$
 \|(I-F)w\|\ge(tc-ds)\|w\|=\frac{c-sb}{\sqrt{1+b^2}}\|w\|.
$$
The right side is strictly positive exactly for $d<c$, equivalently $sb<c$. This includes $c=1$ for every finite slope. At index four this gives exactly four plus modes and zero minus modes.

### Gram throughout the open threshold

Take $z\in Z_F$. Then $\|Hz\|\le d\|z\|$. The **old** reduced gap shows that the squared norm of the part outside $Z_H$ is at most $(d/c)^2\|z\|^2$. Projection onto $Z_H$ is bounded below by $\sqrt{1-(d/c)^2}$. Since both dimensions equal four, the reverse projection preserves this lower bound. For any orthonormal old frame and the Gram of its projections onto $Z_F$,
$$
 \frac{c^2-s^2b^2}{c^2(1+b^2)}I_4
   = (1-d^2/c^2)I_4 \ \le G\le I_4 .
$$
Lean proves this as a quadratic inequality on **every** old vector, together with surjectivity. The same proof in `full_kernel_gram` only needs a residual on the new kernel and a dimension comparison. Using the new gap in the denominator would certify a smaller region. The inspected G1840-13 snapshot explicitly takes $d<c/2$ in its forward implication at line 120. The audit warns against extrapolating that implication to $d<c$.

### Equality and sharp examples

[CriticalPlane](../XuGap/Sprint26CriticalPlane.lean) proves the following construction. Let $0<c,s<1$ and $W\subset Q$ have dimension two with $WHw=s^2 w$ on W. Take $G=s^{-2}W$. Then $\|(I-H)GH\|\le c/s$, $F$ contains W, and $\|(F-H)w\|=c\|w\|$ there. If $y=x+(I-H)Gx$ lies in Q with $x\in H$, then $y-Gx\in H\cap Q=0$. Thus precisely W becomes the minus kernel. Rank stays fixed and the counts become six/two.

For explicit sharpness take eight plus and eight minus coordinates and let H be spanned by $v_j=c e_j^++s e_j^-$ for $j=0,1,2,3$. Write $w_j=-s e_j^++c e_j^-$. Acting on $j=0,1$ only, the graph $Cv_j=bw_j$ attains the angular floor by direct normalization. At $b=c/s$ its minus plane is the W above. A different graph attains the Gram floor. Put
$$
 Cv_j=r w_j+q e_{j+4}^+,\quad r=sb^2/c,\quad
 q=b\sqrt{1-s^2b^2/c^2}.
$$
Its slope is b. In each affected plus plane the occupied reading is proportional to $(c-sr,q)$. The projected squared norm of the old missing unit column is $(c-sr)^2/((c-sr)^2+q^2)$, exactly the displayed Gram constant. The remaining two Gram eigenvalues are one. All coefficients are real and identical on adjacent pairs, so these examples commute with pairwise conjugation followed by the real quarter-turn. These explicit examples are written calculations. The general critical-plane construction is compiler checked. No Wilson configuration or stationary history realizing these examples is asserted.

## 3. Exact six/two and trial six/two

Let $L(A,B)=A\cap B^\perp$. This is precisely the subspace of A annihilated by projection onto B. If the projection from B to A has positive lower bound m, its image is $A\ominus L(A,B)$. On this image the reverse projection has the same lower bound m. Consequently $\dim L(A,B)=\dim A-\dim B$.

For the **exact** old spaces assume only the reduced minus test of Section 1, now at H. For $d<c$ the old reduced tests apply to each sector separately after discarding its old kernel. Thus $Z_F\to Z_H$ and $M_F\to M_H$ have lower bound $m=\sqrt{1-(d/c)^2}$. At equal occupied rank the two losses are equal by the index identity. With exact old counts six/two the new counts are $(6-r,2-r)$ for $0\le r\le2$. A loss of two is equivalent to complete exclusion of the new minus kernel. Complex linear algebra alone allows r equal to one. Excluding this intermediate value requires separate evenness data.

There is a test for r that does not require computing the new kernel. For $B=M_H$, put
$$
 U=F\cap B^\perp,\qquad V=PU,\qquad K=P\ominus V=P\cap U^\perp .
$$
Every $b\in B$ lifts to $b+Cb\in F$ with B projection b. The nonzero old-gap test excludes a pure minus column in U. Hence $\dim U=\dim F-2$, $\dim V=\dim U$, and $\dim K=6$. In K, orthogonality to all $Cb$ is equivalent to orthogonality to F, since the lifts and U span F. Therefore $r=\operatorname{rank}(KC|_B)$ and $Z_F=K\ominus KC(B)$. See [graph_six_two](../XuGap/Sprint26EffectiveRead.lean#L83).

For the **trial** version take the actual minus trial space B of dimension two and a single final F with index four. Require $\|(I-F)b\|\le\eta\|b\|$ on B with $\eta<1$, and lower bound $c>0$ on $Q\ominus B$. These are tests on subspaces, without an exact old kernel. The image $FB$ has dimension two and
$$
 F=FB\oplus U,\qquad Z_F=K\ominus KF(B).
$$
The sum follows by testing $x\in F$ against $Fb$ and using $\langle x,Fb\rangle=\langle x,b\rangle$. The high test makes P injective on U. Again $\dim K=6$ and the counts are $(6-r,2-r)$, now for $r=\operatorname{rank}(KF|_B)$. This is [trial_two_to_six](../XuGap/Sprint26TrialRead.lean#L63). The formula remains valid if B is any two-space satisfying the two estimates. It is important to project **after** removing the regular plus image. Measuring a raw two-column rank can count directions already in V.

## 4. From the two original charged readings to a gap

Write $\sigma$ for a floor of $KF|_B$ and keep c and η from the trial version. In this paragraph assume $B\subset Q$ and $c\le1$. On U the projection P has floor c by the same adjoint argument as in Section 1. For $x=u+Fb\in F$, with $u\in U$, set
$$
 q=\|KFb\|,\quad z=\|(I-K)Px\|,\quad R=\|(I-K)PFb\|.
$$
Then $q^2+z^2=\|Px\|^2$, $q\ge\sigma\|b\|$ and
$$
 c\|u\|\le z+R,\qquad q^2+R^2=\|PFb\|^2\le\eta^2\|b\|^2 .
$$
For any $0\le g<c$ with $g^2(c^2+\eta^2-g^2)\le c^2\sigma^2$,
$$
 (c^2-g^2)(g^2\|u\|^2-z^2)\le g^2R^2
 \le(c^2-g^2)(q^2-g^2\|Fb\|^2).
$$
The first inequality follows by completing the square $((c^2-g^2)z-g^2R)^2\ge0$. The second uses the scalar price, $q\ge\sigma\|b\|$ and contraction of F. Thus $g\|x\|\le\|Px\|$ on F, and adjoint duality gives the same floor for $I-F$ on Q. The proof in [ResponseGap](../XuGap/Sprint26ResponseGap.lean) uses the polynomial condition directly.

### Specialization at the actual BandCount call site

Use $A=\text{trialPlus}$, $B=\text{trialMinus}$, $P=\text{physicalPlus}$, $F=\text{occupied}(d.F)$, $M=\text{onFields}(d.F)$ and $D=\text{bandDirac}(d.F)$. BandData.band_graph supplies `proj`, BothTrials.band_action supplies `action`, and [band_binding](../XuGap/Sprint26Source.lean#L21) gives $D=D_F$. The proof uses the transferred estimates at lines 82–100 of BandCount. The `a+η` in that file is at most $t/n$ and both high tests have reciprocal constant $6n$. The source-supplied `responseBound` is exactly the implication named `signal` after unfolding `mixedTest`. The proof does not assume a direct lower bound on the moving receiver.

Take $y=PFb$ and project onto V. Write $V y=Pu$ for $u\in U$. Then $\|u\|\le6n\|y\|\le6t\|b\|$. For any $p\in A$,
$$
 n|\langle p,D_Fb\rangle|
 \le(n\|KFb\|+6t^2\|b\|)\|p\|,
$$
since $\langle p,Pu\rangle=\langle Fp,u\rangle$. The charged implication gives $\epsilon\|b\|\le32(n\|KFb\|+6t^2\|b\|)$. By the source condition $12(\epsilon+32t)t\le\epsilon$ this yields the admissible floor
$$
 \sigma=\frac{\epsilon}{64n}(1+12t).
$$
For $c=1/(6n)$, $\eta=t/n$, the choice $g=\epsilon/(64n)$ has $g<c$ and satisfies the scalar price because $1+36t^2\le(1+12t)^2$. This proves [shifted64](../XuGap/Sprint26Magnetic.lean#L21) with the original order of choices. In particular no assumption $t\le\epsilon/1024$ is used. The source chooses $t=(1+DC)\epsilon$, where D and C in this last formula denote the scalar path and link costs.

The known index yields four/zero. For $x\in Z_F$, write $x=a+r$ with $a=Ax$. The plus high test on r and $Fr=-Fa$ give $\|r\|\le6t\|a\|$. Projection from $Z_F$ to A therefore has squared floor $1/(1+36t^2)$. Its reverse has this floor on $A\ominus L(A,Z_F)$ and kills precisely the two dimensions in $L(A,Z_F)$. The source estimates used in `band_count_input` are conditional on registration of the actual Band and its original tests.

The two lifted columns are essential. As an algebraic control choose F initially spanned by two pure minus vectors and the plus directions outside six missing columns. Tilt just the occupied minus pair to $b_i+\delta e_i^+$ with $e_i^+$ two of the missing columns. Every nonzero real δ gives response rank two, while the projection chord tends to zero with δ. At zero the counts are six/two. Therefore no positive smallness threshold alone can preserve the full six-column Gram of a sector with an old minus kernel.

## 5. Original clutched residual and Gram

Use the fixed smooth connection of Twisted Band §1, with its chosen positive scale and orientation. Sections are sampled in the original vertex frames by $v_i=J_n\psi_i=n^{-2}\psi_i(o/n)$. The fields have the counting norm. For normalized smooth continuum zero sections, equation (3) has zero continuum derivative term and supplies $\|D_Fv_i\|\le L/n^2$. Here L denotes a bound for the four sample errors, allowed to depend on the fixed blocking ratio. The Riemann Gram input is the actual entry error
$$
 r\ge\max_{i,j}|\delta_{ij}-\langle v_i,v_j\rangle|.
$$
Neither orthonormal sampled columns nor exact zero residuals are assumed.

For any linear T with kernel K and reduced floor c, orthogonal projection gives
$$
 c\|(I-K)x\|\le\|Tx\|,\qquad
 \langle x,y\rangle-\langle Kx,Ky\rangle
 =\langle(I-K)x,(I-K)y\rangle.
$$
Thus the projected Gram entry error is at most $r+(\beta/c)^2$ when the column residuals are at most β. The coefficient estimate in [SampleGram](../XuGap/Sprint26SampleGram.lean) is
$$
 \left\|\sum a_i v_i\right\|^2\ge(1-mr)\sum |a_i|^2,
 \qquad
 (1-mr)\|Tx\|^2\le m\beta^2\|x\|^2
$$
on the m-column span for $mr\le1$. The only loss in the first inequality comes from $r(\sum|a_i|)^2\le mr\sum|a_i|^2$. Hence for four projected columns, $c=\kappa/n$, $\beta=L/n^2$, the finite condition is
$$
 4\bigl(r+(L/(\kappa n))^2\bigr)<1 .
$$
It gives four independent projected columns, with individual norm loss at most $L/(\kappa n)$. A total kernel upper count of four then gives spanning. There are two distinct ways to supply the lower test.

* In `clutched_samples` use the full opposite test. Section 1 supplies the reduced floor automatically and places the whole kernel in plus. In `clutched_stencils` take $T_0,T$ to be the native transported matrices at the reference and actual perturbed links. Compare **the same** $D_F$ to both, with norm errors e and d. It suffices to bound $\|T_0v_i\|+e\|v_i\|$ per column, to exclude dimension five on plus when $\|T_0x\|\le e\|x\|$, and to have opposite floor $\kappa/n+d$ for T. The upper test is applied only to the new exact kernel. No reference minus sample or assumption about the occupied rank enters.
* In `four_from_full_kernel` assume a floor away from the full kernel and a full upper count, with the four samples in plus. Projection onto the full kernel preserves plus by the kernel split. Four independent plus projections exhaust the kernel, so the minus kernel is empty and the full opposite test follows. A dimension upper count alone supplies no lower bound on positive singular values. In particular, `six_obstruction` forces $6(r+(\beta/c)^2)\ge1$ for any six trial columns if the total kernel dimension is at most four.

The finite comparison has the direct chirality convention of Twisted Band and `nativeOccupied_half_eq`. Use the original backward links with the endpoint deck once on the right. Omitting the seam at the flat exterior reference would admit constant color columns, although each original color has an antiperiodic direction. A reflected native coordinate convention exchanges chiral labels and changes the occupied sign. Complementing H alone sends $D_H$ to $I-D_H$ and changes the index sign on balanced chiral spaces. It does not force an exact swap of kernel counts. For instance, if H is all plus except four dimensions, $D_H$ is identity off those four, and every such unit direction becomes a zero of the complement. Neither a raw transported stencil nor an unshifted six/two trial reference may be substituted for the clutched occupied projection.

These arguments concern the projected sample Gram before orthonormalization. The positive-pair orientation, the reduced determinant in Twisted Band (9) and the physical interacting measure require their own source inputs. The finite proof supplies no new estimate for those objects.
