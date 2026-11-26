# Independent AI scope review of the reduction to bad-cell centers

Human operator Li Botao. Independent reviewer OpenAI Codex, 26 November 2026. Wilson–Majorana route, milestone B08. Physical matrices from [PR167][pr]. Inputs: the [simultaneous good-cell law][good], the [deterministic anchor comparison][anchor] and its [independent exact review][anchor-review].

**Pointwise verdict.** Use centered ratio-three tori admitting both steps, with each period larger than the fixed October patch box as in the good-cell theorem. Fix the fine field, the genuine tags of positive likelihood and the intermediate field. Let $\mathcal B$ consist of those final nine-cells where either a fine plaquette in the enclosing patch exceeds the specified chord tolerance $\epsilon/2$, or the chord of one of the 216 internal intermediate bonds relative to its own tagged prediction exceeds $\eta=\kappa/64$. For $\kappa=173/2052000$, the good-cell constant is
$$
c=643/21600-\kappa/2=121997/4104000,
\qquad c-1/72=64997/4104000>0.
$$
The $\kappa/2$ price includes both the fine/predictor error and the additional outgoing-link error. This is a bound on the sampled local joint form with just its internal fine kinetic edges. All intercell kinetic terms are nonnegative. The cited absolute-law theorem covers $-1/2592\le m\le0$. The deterministic comparisons also work on $|m|\le1/2592$: increasing the bare mass at fixed fields adds a nonnegative term to the uneliminated fine-variable form.

Let $y$ vanish at the intermediate center in each bad cell; elsewhere it is unrestricted. On a good cell the local Hermitian joint form is at least $c(\|x\|^2+\|y\|^2)$ for the restricted fine and intermediate spins. On a bad cell, the Neumann anchor certificate proves *two* local lower bounds: at least $(\|x\|^2+\|y\|^2)/17568$ and strictly greater than $\|y\|^2/4608$ when $y\ne0$. Both are obtained using only the same internal edges. Summing and keeping the first bound gives a uniform joint gap on every fine variable and all intermediate variables except these $|\mathcal B|$ centers. Summing the second bounds and substituting the actual $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ gives
$$
\operatorname{Re}(P L_2P)|_{\operatorname{ran}P}>
I/4608 ,
$$
where $P$ removes the bad centers only. The first Schur row vanishes by this substitution even when $x$ extends into other cells. The expressions are pointwise quadratic forms; a source-dependent choice of trial vector needs no independence from the tags.

For the larger threshold instead impose $y=0$ on all 81 intermediate sites in each bad cell. There the first variance estimate on every fine three-cell gives $\|x\|^2\le(49/2)W+\|Q_1x\|^2$, with $W$ the internal fine Wilson half-gradient. Consequently that bad-cell joint form is at least
$$
(2/49-1/2592)\|x\|^2=(5135/127008)\|x\|^2\ge0 .
$$
The good cells then give the stronger bound $c\|y\|^2$ on the complete tested joint form. The same Schur substitution proves strict compression positivity above $1/72$ on this subspace.

**Counts, signs and sources.** Write $V_2$ for the number of final cells. There are $81$ intermediate sites with twelve complex spin-color coordinates in each, totaling $972V_2$. For either threshold $h$ the number of singular values of $L_2$ at most $h$ and the number of eigenvalues of $\operatorname{Re}L_2$ at most $h$ are bounded by
$$
\begin{array}{c|cc}
h & 1/4608 & 1/72 \\ \hline
\text{upper count} & 12|\mathcal B| & 972|\mathcal B|
\end{array}
$$
Indeed an eigenspace sum exceeding the stated codimension would intersect the corresponding compression test space. In that space $\|L_2y\|\,\|y\|\ge\operatorname{Re}\langle y,L_2 y\rangle>h\|y\|^2$. The same argument holds for $L_2^\dagger$ with the same Hermitian part. Counts for the real parts of eigenvalues of the nonnormal matrix do not follow. The global lower floor from the full first-step recentering is $\operatorname{Re}L_2\ge [3m/(1+m)]I$ for the negative mass cap. This floor bounds the sizes of its negative Hermitian eigenvalues, while the count controls their number.

The exact elimination of original fine spins and intermediate spins in $\operatorname{ran}P$ uses two charge-compatible invertible blocks with positive oriented Pfaffian ratios. Every zero reconstructs uniquely from a zero of the Schur matrix on the remaining $12|\mathcal B|$ coordinates. Their site fibers preserve the original charge form and orientation. If $\mathcal B$ is empty the original normalized joint Pfaffian is positive. Its sign in general is the sign of the normalized surviving Pfaffian. The latter is homogeneous of degree $6|\mathcal B|$ in the entries of its skew matrix. If the surviving operator norm is bounded by $M$ its absolute normalized Pfaffian is at most $M^{6|\mathcal B|}$ in the original unitary charge normalization. Qualifying source claims: the remaining Berezin algebra has at most $12|\mathcal B|$ generators, but the eliminated Gaussian source contacts, shifted rows and contact exponentials remain in the full source polynomial. Those contacts can have higher degree in the original external generators. The block inverse formulas introduce rational dependence on link coordinates; the surviving Pfaffian degree in its own matrix entries should not be read as a polynomial degree in the original link variables. A sign probability bound from this argument alone is $\mathbb P(\operatorname{Pf}<0)\le\min\{1,V_2p_{\rm bad}\}$ under the applicable positive law.

**Probability and local projectors.** With the final link field integrated and the original positive joint absolute-Pfaffian law, cell translations preserve the law and restore the thermal seam by a unitary change of spin frame. Against the bare normalized product-Haar/tag prior the entropy comparison in [the fixed-patch estimate][good] uses the uniform determinant exponent $6(V_0+V_1)$ for the full joint Pfaffian. Here $V_0,V_1$ are fine and intermediate site counts. It gives
$$
p_{\rm bad}=\mathbb P(C\in\mathcal B)
\le \frac{8(D+1)^4}{\epsilon^2 V_2}\mathbb E\,\mathrm{energy}(U)
  +\frac{2}{\eta^2 V_2}\mathbb E N .
$$
Here $D$ is the enclosing patch side parameter and $N$ is the sum of tagged outgoing-link prices. The coefficient eight comes from the fine tolerance $\epsilon/2$ and squared chord equal to twice the price. Enclosing boxes overlap on a fine plaquette at most $(D+1)^4$ times; the 216 intermediate internal bonds in distinct boxes are disjoint. For fixed $b>0$ and $z=b\beta$, the entropy upper bound and $V_0/V_2=9^4$, $V_1/V_2=3^4$ imply $p_{\rm bad}\le C_b(1+\log\beta)/\beta$ for sufficiently large $\beta$, uniformly on the source's admitted volumes and mass range. The same conclusion holds in the corresponding pure Wilson and absolute bare-Pfaffian laws by their separate partition estimates. For the bare Pfaffian its one-link degree bound is 24; in its Haar interpolation bound the trigonometric degree becomes 48, giving the factor $r^{49}\sin^2(r/2)$ at cap angle $r=\beta^{-1/2}$. These exponents concern the original absolute-weight proof.

Taking expectations of the pointwise counts and dividing by $972V_2$ gives upper relative densities $p_{\rm bad}/81$ and $p_{\rm bad}$. Use either left or right singular spectral projector onto $[0,h]$ (defined using singular values), or the Hermitian spectral projector onto $(-\infty,h]$. For a squared-singular-value operator use its interval $[0,h^2]$. Each projector transforms by unitary conjugation under whole-nine-cell translations. If $P_C$ is the coordinate projection of the $972$ intermediate spins in one fixed cell, invariance gives $\mathbb E\operatorname{tr}(P_C\Pi P_C)=\mathbb E\operatorname{rank}(\Pi)/V_2$. Its unnormalized upper bounds are $12p_{\rm bad}$ and $972p_{\rm bad}$. For a spinor $v$ supported on a fixed union of $n$ cells and obeying $\|v\|\le M$ pointwise, including arbitrary gauge dependence,
$$
\mathbb E\|\Pi v\|^2\le M^2\min\{1,\,12n p_{\rm bad}\}
\quad\text{or}\quad
M^2\min\{1,\,972n p_{\rm bad}\},
$$
respectively, by the positive local trace bound. Neither an operator-norm bound for $\Pi$ nor pointwise spatial support of its eigenvectors follows. For a fixed final gauge field the pointwise rank estimates still hold, and integrating counts against any specified positive conditional law bounds them by its own expected number of bad cells. The translation conversion to a fixed-cell trace and the volume-uniform entropy number require the corresponding symmetry and probability inputs; they are proved here with the final field integrated. An arbitrary signed expectation does not inherit these positive probability inequalities.

This analytic review checked the rational differences, both threshold compressions, the source variance normalization, and the probability exponents against the cited inputs. No cluster calculation or external posting was made. The surviving-center sign and the physical interacting Ward root remain unsolved.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[good]: absolute_joint_mean.md
[anchor]: anchor_complement.md
[anchor-review]: anchor_complement_review.md
