# Equality, sample Gram matrices and the charged response

Written supplement to Sprint 26. Sections 1–3 distinguish the claims of the checked finite statements from their endpoint extensions. Section 4 proves a stronger estimate when one keeps the original two charged readings before they are compressed to a single implication.

## 1. The same orthogonal projection

Write $Q=I-P$ for minus spin. In formulas an orthogonal projector also denotes its range. BandData.band_graph identifies the orthogonal projection $F$ onto the final occupied graph with the action of the matrix on fields. BothTrials.band_action then gives
$$
 D_F=(2P-I)(F-Q)=PF+Q(I-F)=\tfrac12[I+(2P-I)(2F-I)] .
$$
This order matters for mixed entries. Since $F-Q=FP-(I-F)Q$ has orthogonal summands on each input,
$$
 \|D_Fx\|^2=\|FPx\|^2+\|(I-F)Qx\|^2,\qquad
 \ker D_F=Z_F\oplus M_F,\quad Z_F=P\cap F^\perp,\quad M_F=Q\cap F .
$$
The kernel and cokernel of $P|_F$ are $M_F,Z_F$. Thus $\dim Z_F-\dim M_F=\dim P-\dim F$. The squared singular operator on plus is $PFP|_P$ and on minus is $Q(I-F)Q|_Q$. In the open spectral interval $0<\lambda<1$, $QF$ sends a unit plus eigenvector of eigenvalue $\lambda$ to a minus eigenvector of that eigenvalue and norm $\sqrt{\lambda(1-\lambda)}$. Indeed $F^2=F$ gives $FQFu=(1-\lambda)Fu$. The reverse map $PF$ has the same property, so multiplicities agree. This calculation gives no pairing of zero or unit multiplicities. A floor $0<c\le1$ on the reduced minus space transfers to the full reduced space with the **same** $c$, including any unit directions. In the absence of interior eigenvalues this remains a lower bound, with no claim of equality of the two minima.

These identities apply both to Twisted Band (2) and to the magnetic trial calculation with their respective final projections. They do not identify the clutched connection, the unshifted trial reference, the transported stencil and the final graph with each other.

## 2. Equality of the graph angle

Assume $0<c\le1$, $\dim P-\dim H=4$ and $\|(I-H)w\|\ge c\|w\|$ on all of $Q$. Set $s=\sqrt{1-c^2}$. For $F$ the graph over $H$ of $C=(I-H)G H$ with $\|C\|\le b$, let $t=1/\sqrt{1+b^2}$ and $d=bt$. The graph distance to $H$ of the normalized column $x+Cx$ is $\|Cx\|/\sqrt{\|x\|^2+\|Cx\|^2}$. Equal dimensions give the reverse bound by taking the adjoint of the invertible projection between the spaces. The norm of the projection difference is the maximum of the two directed distances by orthogonal splitting. Thus the actual chord equals $\|C\|/\sqrt{1+\|C\|^2}$, while $d$ is a budget.

On $Q$, splitting at $H$ gives the floor $ct-sd$ for $I-F$. It is positive precisely when $d<c$. On this **open** interval the new counts are four/zero. For $z\in Z_F$, $\|Hz\|\le d\|z\|$. Applying the old reduced bound to $(I-Z_H)z$ and reversing the projection between the equal-dimensional kernels gives
$$
 (1-d^2/c^2) I\le (Z_F|_{Z_H})^*(Z_F|_{Z_H})\le I .
$$
The denominator here is the **old** floor. For $\|C\|=b<c/s$ with $0<c<1$, the two examples in 26/PROOF.md, lines 52–57, give equality in the angular and Gram estimates separately. In the Gram example set $r=sb^2/c$ and $q^2=b^2-r^2$. The squared projection is $(c-sr)^2/((c-sr)^2+q^2)=1-d^2/c^2$. This quotient becomes $0/0$ at $b=c/s$.

### Endpoint correction and strengthening

Let $d=c<1$. If $w\in M_F$, then
$$
 c\|w\|\le\|(I-H)w\|=\|(F-H)w\|\le c\|w\|.
$$
Thus $w$ lies in the top eigenspace of $QHQ|_Q$ for eigenvalue $s^2$ (use positivity of $s^2I-QHQ$ on $Q$). Within that eigenspace the additional condition $CHw=(I-H)w$ is necessary and sufficient for membership in $M_F$, by the graph formula. Chord equality alone does not force a crossing. For instance an extremal old column $v=c e^++s e^-$ tilted by $-(c/s)(-s e^++c e^-)$ has nonzero plus component $2c e^+$ before normalization, with chord $c$ and no new minus mode. The opposite tilt on two such orthogonal columns produces exactly six/two as in critical_six_two, keeping the other columns fixed.

**At the endpoint, projection from the old four columns into the whole new plus kernel is still injective.** Indeed a vector $z\in Z_H$ orthogonal to $Z_F$ belongs to $PF$ by finite dimensionality. Write $z=Px$, $x\in F$. Then
$$
 s\|x\|\le\|Hx\|=\|HQx\|\le s\|Qx\| .
$$
The first inequality uses the chord bound and the last the full old opposite test. Since $s>0$, this forces $z=0$. If new minus columns occur, the projected old columns no longer span the larger plus kernel.

There is no positive uniform Gram floor at this endpoint. In the example above include a missing old unit plus vector $e$ orthogonal to $e^\pm$. Tilt $v$ by $r(-s e^++c e^-)+\sqrt{b^2-r^2}\,e$ with $b=c/s$ and $0<r<b$. Take three further missing plus vectors. For a paired example use two copies of the affected block and two further missing plus vectors. All other occupied columns may be fixed pure plus directions in an orthogonal summand. Every such graph has chord exactly $c$, no minus kernel, and the squared projection of $e$ equals
$$
 \frac{s^2(b-r)}{s^2(b-r)+b+r}\longrightarrow0\quad(r\uparrow b).
$$
At $r=b$ the new pure minus column instead frees the whole affected plus plane. For any larger chord $c<d<1$, take $b=d/\sqrt{1-d^2}$ and $r=c/s<b$ in the same tilt. Its plus component is now a nonzero multiple of $e$. The projection of the old missing column $e$ onto $Z_F$ is exactly zero even though the counts are four/zero. This proves that the closed threshold for injectivity is sharp. When $c=1$, every finite graph already has $d<1$.

If the old minus kernel has dimension two, the old full opposite hypothesis fails. For an exact six/two input under the reduced bound and $d<c$, the effective rank in graph_six_two is that of $K C|_{M_H}$, where $K=P\ominus P(F\cap M_H^\perp)$. For the actual trials $B\subset Q$ use $K=P\ominus P(F\cap B^\perp)$ and $KF|_B$. Indeed $F=FB\oplus(F\cap B^\perp)$, the low test below one makes $\dim FB=2$, and the high test makes $P$ injective on the second summand. Index four gives $\dim K=6$ and $Z_F=K\ominus KF(B)$. The two counts are $(6-r,2-r)$ for effective rank $r$. In the graph case the lifts of $M_H$ are $w+Cw$ and $Kw=0$, which explains the different map. A raw rank prior to compression need not be the effective rank.

## 3. A distinct threshold for the clutched samples

Let $T$ have full reduced floor $c>0$, write $E=\ker T$, and take four samples with preprojection Gram entry errors at most $r$ and individual residuals at most $\beta$. Put $\Delta=\beta/c$. Orthogonal splitting gives $\|(I-E)v_i\|\le\Delta$ and
$$
 G_{Ev}=G_v-G_{(I-E)v},\qquad
 G_{Ev}\succeq (1-4r-4\Delta^2)I .
$$
Indeed the first error costs at most $r(\sum |a_i|)^2$ on coefficients $a$, and the leakage costs at most $\Delta^2(\sum |a_i|)^2$. Hence the strict threshold in clutched_scale is correct with $c=\kappa/n$, $\beta=B_0/n^2$ and $\Delta=B_0/(\kappa n)$. $B_0$ is a sample error constant for the fixed connection and blocking ratio. An upper count of four then gives spanning. With only a full reduced bound and total count, the four samples must be plus to infer four/zero by this argument. With the full opposite test this extra chirality input is unnecessary.

**Equality can fail for general complex samples even for an overlap.** Let $P$ have orthonormal basis $e_1,\ldots,e_4,u$ and take $F$ spanned by $cu+\sqrt{1-c^2}\,w$ with unit $w\in Q$, $0<c\le1$. The reduced floor is $c$ and $Z_F$ is spanned by $e_1,\ldots,e_4$. Take
$$
 v_i=e_i-\tfrac14\sum_{j=1}^4 e_j+\Delta u,\qquad 0\le\Delta\le1/2 .
$$
Here $r=1/4-\Delta^2$ and $\beta=c\Delta$. The projected columns sum to zero, although $4(r+\Delta^2)=1$. This is a finite control example.

**Paired refinement.** If $v_2=Jv_1,v_4=Jv_3$ for an antiunitary $J^2=-I$ and $E$ commutes with $J$, the better sufficient condition is
$$
 (1+\sqrt2)r+2\Delta^2<1 .
$$
Each diagonal pair block of $G_v$ is scalar. The off-diagonal block has rows of the form $(a,b),(-\bar b,\bar a)$ up to conventions, so its norm is at most $\sqrt2\,r$. Thus $G_v\succeq[1-(1+\sqrt2)r]I$. For the leakage, each pair consists of orthogonal vectors of equal norm at most $\Delta$. The combined synthesis map has squared norm at most $2\Delta^2$ by the triangle inequality and Cauchy–Schwarz on the two pair norms. Subtract the leakage Gram. This refinement uses exact pairing of the sampled columns and the true kernel. The generic Lean threshold requires neither.

The paired bound is sharp for these finite data. Double the one-column occupied block above with its $J$ partner and take two missing pairs. For $r,\Delta\ge0$ on the paired boundary put $k=1-r-\Delta^2$. Use as first pair the columns of $\sqrt k\,(e,Je)+\Delta(u,Ju)$, with $e$ a missing unit vector. Use as second pair the columns of $-\sqrt k\,(e,Je)+\Delta(u,Ju)$ multiplied on the right by the real rotation through $\pi/4$. The columns stay paired. Each diagonal Gram entry is $1-r$ and each cross entry has modulus $(k-\Delta^2)/\sqrt2=r$. All four residuals have norm $c\Delta$ and the projected rank is two. This concerns finite sample data, without any assertion of realization by smooth zero sections.

## 4. Checking the denominator and retaining the two readers

Assume $n\ge1$, $0<\epsilon\le1/4$, $t\ge0$ and $12(\epsilon+32t)t\le\epsilon$. At BandCount lines 82–100 use the same $F$ throughout, $A=\mathrm{trialPlus}$ and $B=\mathrm{trialMinus}$. Before rewriting the price by adding zero, $n(a+\eta)\le t$, so $n\|Fp\|\le t\|p\|$ and $n\|(I-F)b\|\le t\|b\|$ for $p\in A,b\in B$. Write $c=1/(6n)$ for the high floor on $Q\ominus B$, $U=F\cap B^\perp$, $V=PU$, $K=P\ominus V$. Complementarity gives $\|Pu\|\ge c\|u\|$ on $U$ since $Qu\in Q\ominus B$ and the adjoint of $F|_{Q\ominus B}$ has norm at most $\sqrt{1-c^2}$. For $y=PFb$, write $\operatorname{proj}_V y=Pu$. Then
$$
 \|u\|\le6n\|y\|\le6t\|b\|,\qquad
 n\|A D_F b\|\le n\|KFb\|+6t^2\|b\|.                 \tag{1}
$$
Here $A$ acts as a projector. The last estimate follows from $\langle p,Pu\rangle=\langle Fp,u\rangle$. The pinned mixedTest and responseBound say $n\|AD_F b\|\ge\epsilon\|b\|/32$. Consequently
$$
 n\|KFb\|\ge(\epsilon/32-6t^2)\|b\|
 \ge\frac{\epsilon}{64}(1+12t)\|b\|,
$$
since the last inequality after multiplication by 64 is exactly $12(\epsilon+32t)t\le\epsilon$.

For completeness, if $K F|_B$ has floor $\sigma$ and $\eta_*=t/n$, a sufficient price for a full opposite floor $0<g<c$ is
$$
 g^2(c^2+\eta_*^2-g^2)\le c^2\sigma^2 .             \tag{2}
$$
Write $x=u+Fb\in F$ orthogonally with $u\in U$. Put $z=\|VPx\|$, $R=\|VPFb\|$, $q=\|KFb\|$. Then $c\|u\|\le z+R$ and $q^2+R^2\le\eta_*^2\|b\|^2$. Completing the square $((c^2-g^2)z-g^2R)^2\ge0$ gives
$$
 (c^2-g^2)(g^2\|u\|^2-z^2)\le g^2R^2
 \le(c^2-g^2)(q^2-g^2\|Fb\|^2),
$$
where the second inequality uses (2), $q\ge\sigma\|b\|$ and contraction of $F$. Thus $\|Px\|\ge g\|x\|$. Taking adjoints of $Q|_F$ gives the opposite floor and Section 1 gives the reduced floor.

With $g=\epsilon/(64n)$ we have $g<c$ from $\epsilon\le1/4$, and $\sigma=g(1+12t)$ suffices since $1+36t^2\le(1+12t)^2$. The index supplies four/zero. For $x\in Z_F$ write $x=p+w$ with $p=Ax$. The plus high test and $Fw=-Fp$ give $\|w\|\le6t\|p\|$. Hence the six-dimensional trial Gram after projection has exactly two zero eigenvalues and four eigenvalues at least $1/(1+36t^2)$ in an orthonormal trial frame, by adjoint singular values. These are the checked claims of band_count_input. Actual use still requires the upstream field, projection, submodule and price arguments.

### Stronger written estimate with the original uncompressed inputs

Retain the actual two responses of Magnetic Opposite (3) and the original six-column Gram estimate. Take $n$ beyond the maximum of the ready threshold, the preferred common_gram threshold and the response_error threshold for the moved matrix at $2B_{\rm cost}+D_{\rm cost}$. This is a common finite delay after fixing the same parameters. The existential responseDelay in GridChoice promises only responseBound. Its statement alone does not supply these stronger data.

The sampled neutral columns $w_0,w_1$ are orthonormal by GroundGram.neutral_gram. The readers $R_0,R_1\in A$ are orthogonal by mixed_charge. Since common_gram gives $6r\le1/2$, each $\|R_i\|^2\ge11/12$. Write $V_j$ for the sampled neutralResponse columns. By response_grid,
$\langle R_i,V_j\rangle=\delta_{ij}\|R_i\|^2$. For $b=\sum b_j w_j$ project $nD_F b$ onto the normalized reader pair. The leading vector has norm at least $\epsilon\sqrt{11/24}\,\|b\|$ since $n|\mathrm{signal}|=\epsilon/\sqrt2$. The two error columns together cost at most $(\epsilon/32)\sum |b_j|\le\sqrt2\,\epsilon\|b\|/32$. Thus
$$
 n\|A D_F b\|\ge\epsilon\big(\sqrt{11/24}-\sqrt2/32\big)\|b\|.
$$
By (1), $6t^2\le\epsilon/64$, $\sqrt{11/24}\ge2/3$ and $\sqrt2\le3/2$, we may take $\sigma=29\epsilon/(48n)$. Now $t\le1/1024$ from the original smallShift, and
$$
 (3/5)(1+6t)\le (3/5)(1+6/1024)<29/48 .
$$
Hence $g=3\epsilon/(5n)$ satisfies (2) because $\eta_*/c=6t$ and $g<c$ for $\epsilon\le1/4$. This improves both opposite and full reduced floors **when the two original estimates are retained**. It changes neither the choice of $\epsilon$ nor the graph. The improvement is a paper result, separate from the Lean theorem at $64n$.

### Why the compressed response alone cannot give the stronger constant

For an algebraic control take $\epsilon=1/4096$, $t=2\epsilon$, $n\ge1$ and $h=\epsilon/(16n)$. Let $A=P$ have dimension six, let $B$ be a two-plane in $Q$, and write $p_i,b_i$ for two orthonormal plus vectors and an orthonormal basis of $B$. Take $F$ spanned by $h p_i+\sqrt{1-h^2}\,b_i$ for $i=1,2$. Then $\dim P-\dim F=4$, the plus high test is vacuous, and $I-F$ is the identity on $Q\ominus B$. Both trial low norms are $h$, so one may use $a=h,\eta=0$. The parameters satisfy smallShift since $1560\epsilon^2\le\epsilon$. For $b\in B$,
$$
 n\|AD_F b\|=\frac{\epsilon}{16}\sqrt{1-h^2}\,\|b\|\ge\frac{\epsilon}{32}\|b\|.
$$
This is exactly enough for responseBound, but $\|(I-F)b\|=h\|b\|$. Thus a stronger reader estimate really does use more information. Direct sums with identity overlap blocks can make both high tests nonvacuous. No physical realization of this control is asserted.

No finite estimate here constructs a stationary history, an interacting bound, a marked numerator or a vacuum denominator. The new estimates do not identify the magnetic trial background with the clutched background.
