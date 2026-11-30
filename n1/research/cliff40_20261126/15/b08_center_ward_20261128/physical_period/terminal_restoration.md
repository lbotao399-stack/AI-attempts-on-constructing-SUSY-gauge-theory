# Restoring both the vacuum and the six Ward rows from the October clamp

Issue 149, Wilson–Majorana B08.3, input `9bdfddadeb7de15385bcd472cf549bf213fb44ee`. Li Botao, human operator. OpenAI Codex, derivation. The block product is $L=3^k$ with $k\ge1$ and $L\mid N$. At each history retain its actual composed contact $c_L$, its path average $Q_L$ and the original antiperiodic fine Wilson matrix $D=D_W(m)$. Write $n=6(N/L)^4$ for the number of terminal charge pairs. The fine operator with terminal fermions set to zero is
$$
 A=D+B,\qquad B=L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 0\le B\le(3/L)I,\qquad \operatorname{rank} B\le2n .
$$
Its original vacuum includes $w=\det(c_L)^{1/2}$ multiplying the charge-normalized fine Pfaffian of $A$. These identities follow by Gaussian composition at fixed gauge history. Integrate all outgoing gauge variables with their normalized October transition kernels. [Original Gaussian and contact, (4)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md) · [Terminal Ward rows](../reviews/physical_ward_terminal_integration.md)

## Contraction at every depth

Assume $\operatorname{Re}D=(D+D^\dagger)/2\ge hI$, $h>0$. Put $H=hI+B$. The Hermitian part of $H^{-1/2}AH^{-1/2}$ dominates $I$. Its inverse has norm at most one by Cauchy–Schwarz. Thus for the terminal correction $T=B^{1/2}A^{-1}B^{1/2}$,
$$
 \|T\|\le\|B^{1/2}H^{-1/2}\|^2
 \le\frac{3}{Lh+3}=\rho<1,\qquad
 \max\{\|A^{-1}B^{1/2}\|,\|B^{1/2}A^{-1}\|\}\le\sqrt{\rho/h}.
$$
All products keep their indicated order. For $q\ge1$ use the $q$-term approximation to the fine propagator
$$
 \sum_{\substack{0\le j<q\\\mathrm{penalty\ insertions}}} A^{-1}(BA^{-1})^j.
$$
Factoring each nonconstant term as $A^{-1}B^{1/2}T^{j-1}B^{1/2}A^{-1}$ bounds the norm of the tail by $h^{-1}\rho^q/(1-\rho)$. The infinite series equals $D^{-1}$ by multiplication by $A-B$, or the finite resolvent identity. In particular the contraction holds also when $Lh\le3$.

## Vacuum orientation and truncation

The real path $A-tB$, $0\le t\le1$, has Hermitian part at least $hI$ and retains the original Majorana charge symmetry and real Pfaffian. Its charge-normalized Pfaffian is positive by continuous deformation within the accretive matrices to the identity. Sylvester's determinant identity along that path gives
$$
 \log\frac{\operatorname{Pf}(C_fD)}{\operatorname{Pf}(C_fA)}
 =\tfrac12\log\det(I-T)
 =-\tfrac12\sum_{\substack{j\ge1\\\mathrm{trace\ powers}}}\frac{\operatorname{tr} T^j}{j}.
$$
The real logarithm is fixed at $t=0$ in $\det(I-tT)$. Its power-series coefficients are real, since this determinant is the square of a real Pfaffian ratio for real $t$. At most $2n$ eigenvalues of $T$ counted with algebraic multiplicity are nonzero. Consequently $|\operatorname{tr}T^j|\le2n\rho^j$ for $j\ge1$, without any normality assumption.

Multiply the original clamped vacuum by $w^{-1}$ and by the exponential of the displayed sum truncated at $j=q$, including its factor $-1/2$. Relative to the original bare vacuum, the result lies between $e^{-\epsilon}$ and $e^{\epsilon}$, where
$$
 \epsilon=\frac{n\rho^{q+1}}{(q+1)(1-\rho)}.
$$
This is a relative estimate even for exponentially small vacuum weights. Only traces of a terminal-rank matrix are required. The trace of $T^j$ equals that of the $j$th power of $L^{-1}c_L^{-1/2}Q_LA^{-1}Q_L^\dagger c_L^{-1/2}$ by cyclicity. Thus the fine inverse in every term is the clamped inverse.

## Physical integration at both test masses

At the prescribed positive endpoint $m=1/2592$ the fine covariant Wilson half-Laplacian is nonnegative, so take $h=m$ on every field. For the unrestricted gauge integral use the spatially averaged source and summed sink, whose one-row norm product is bounded by $96$, also for the weighted translates of a centered derivative. The point-probe expectation equals this spatial average by translation invariance. For any of the six physical rows, form the normalized expectation with the truncated vacuum and the $q$-term propagator. The absolute error is bounded by
$$
 \frac{96}{h}\left[\frac{\rho^q}{1-\rho}+e^{2\epsilon}-1\right].
$$
Indeed normalized positive densities differ by a factor in $[e^{-2\epsilon},e^{2\epsilon}]$. Use the propagator error in the approximating probability and the exact row bound $96/h$ for the change of density. If each exact normalized row has modulus at most $96/h$ and each approximation has error at most $d$, either original two-history determinant has error at most $4(96/h)d+2d^2$, by expanding its two products. Take each row expectation before forming these products. [Ward contractions and source norms](../reviews/open_temporal_slab.md)

At $-12/(25\beta)\le m\le0$ and $\beta=4\log N$, use this construction on the bare forest event $G$ with $h\ge c/\beta$. Normalize there with its approximating positive vacuum. The bare absolute vacuum and each bare first-cofactor integral on $G^c$, in original signed partition units, are at most $C e^{-c'\beta^2}$ and $C h^{-1} e^{-c'\beta^2}$, respectively. Subtracting the $G$-conditioned ratio from the original ratio therefore adds at most $96 C h^{-1}e^{-c'\beta^2}$ to the row error. For a point probe under translation-breaking pins replace $96$ by $96N^{3/2}$. The truncation applies to every normalized October history over $G$. On $G^c$ the clamped Berezin polynomial with the compensating quadratic insertion restores every original coefficient exactly through degree $n$, including at singular fields. The adaptive estimate below reduces the degree needed at a prescribed integrated accuracy. [Bare forest coefficients and uniform pins](conditional_angular_forest.md)

For any fixed $p>0$, choosing
$$
 q\ge (1+3/(Lh))(p+8)\log N
$$
makes the displayed truncation errors $o(N^{-p})$ uniformly over compatible depths in either regime. Indeed $-\log\rho\ge1-\rho$, $n\le6N^4$, and $h^{-1}$ and $(1-\rho)^{-1}$ grow at most linearly in $\log N$. This restores both physical vacuum normalization and marked propagators at specified accuracy. Determining the signs of the resulting unrestricted products still requires evaluating their signed contractions. The frozen B08.3.3–B08.3.5 criteria remain open.

[Exact noncommuting finite checks](check_terminal_restoration.py) · [Separate scope review](../reviews/clamped_vacuum_restoration.md)

## Exact flat-sector check

Take a flat field, one factor-three step, $N/3$ odd, zero spatial momentum and coarse time-translation eigenvalue $-1$. Translation around the temporal torus then gives the original antiperiodic sign. On the three fine residues the forward shift is
$$
 \begin{pmatrix}0&1&0\\0&0&1\\-1&0&0\end{pmatrix}.
$$
In either temporal spin sector $D=(1+m)I$ minus this shift or its transpose. Every entry of $B$ equals $1/3$. The single nonzero eigenvalue of $T$ is $(3m^2+7m+3)/(3m^3+12m^2+16m+9)$. Each of the twelve spin–colour components has this same three-residue determinant ratio. At $m=1/2592$ the bare-to-clamped sector Pfaffian ratio after stripping $w$ is therefore exactly $(34848680545/52278618241)^6$. The rational and symbolic replay checks both orderings of the temporal shift and the first eight inverse remainders for each. The other coarse momenta enter the full lattice vacuum separately. [Finite replay](check_terminal_restoration.py)

## Negative masses with a prescribed error below the forest exception

Use the same bare adaptive forest on the entire signed mass window above. At each fine field its flagged boxes select the site projection $P$. The positive mass bonus is $dP$, $d=u/\beta$, with $u$ fixed as in the pinned forest. The augmented fine operator $D+dP$ has Hermitian part at least $H_0=\theta W+h'I$, where $W$ is the original covariant Wilson half-Laplacian and $h'=c/\beta>0$. The auxiliary probability uses its **bare** positive Pfaffian. Denote its mass by $Z_{\rm aux}$. The bare signed partition satisfies $Z_m\ge Z_{\rm aux}/2$ eventually. A specified collection of flagged boxes of total fine volume $v$ has auxiliary probability at most $e^{-c_0v}$. Each individual box has at least $c_1\beta^2$ sites. Attach the original normalized October gauge kernels unchanged. [Bare adaptive forest and mass restoration](../reviews/conditional_angular_forest.md)

On each of these histories apply the preceding contraction to the augmented clamp $A+dP$. Use the comparison $H=H_0+B$ and $\rho=3/(Lh'+3)$. Both $\|H_0^{1/2}H^{-1/2}\|\le1$ and $\|B^{1/2}H^{-1/2}\|\le\sqrt\rho$ follow in quadratic-form order. The exact augmented propagator, sandwiched between two $H_0^{1/2}$ factors, has norm at most one. The corresponding error of its $q$-term approximation has norm at most
$$
 \frac{\rho^q}{1-\rho}.
$$
The terminal log error remains at most $\epsilon=n\rho^{q+1}/[(q+1)(1-\rho)]$. The augmented clamped vacuum and cofactors themselves can be evaluated by inserting the finite exponential of the site mass bonuses into the original clamped Berezin integral. This operation permits singular original $A$; all inverses used in the approximation have an accretive augmented precision.

There are $M=6\operatorname{tr}_{\rm sites}P$ fine charge pairs in the boxes. Starting from the augmented covariance and vacuum, remove their bonuses by expanding the compensating Grassmann exponential, with the original mass-pair coefficient $d$ per chosen pair. It suffices to retain at most $J$ such pairs. To bound the error, first take $2j$ external unit fine rows at a fixed source order $j$. For each subset of $s$ mass pairs the exact term is its Wick Pfaffian times $d^s$ and the augmented bare vacuum. The on-site heat estimate bounds the product of the two $H_0^{-1/2}$ row norms for a chosen pair by a fixed $C$. Every external row costs at most $(h')^{-1/2}$. The same estimates apply to charge transposes because $H_0$ is real and spin-trivial. [Heat and Wick estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_spatial_row_heat_review.md)

Assume $\rho^q/(1-\rho)\le1$ and $\epsilon\le1$. Along the segment from the exact to the approximate covariance the sandwiched norm is at most two. Each term of the derivative of a compressed Pfaffian consists of one erroneous entry and its complementary Pfaffian. By the Gram determinant bound, summing the at most $(2j+2s)^2$ choices costs at most
$$
 C_j(h')^{-j} C^s\,\frac{\rho^q}{1-\rho}
$$
after increasing the fixed $C$ to absorb $2^s(1+s)^2$. Both ends of the segment are charge-skew after multiplication by the charge inverse, since every retained matrix word is unchanged by reversing its factor order and taking the charge transpose. Multiplying by the approximate vacuum also costs at most $C_j(h')^{-j} C^s(e^\epsilon-1)$ relative to the augmented bare vacuum. Summing these errors over retained subsets gives a factor at most $(1+Cd)^M$.

Choose $\kappa>0$ so small that $6\log(1+C\kappa u)<c_0/2$. Eventually $\kappa\beta\ge1$. Expand the product over boxes of $1+[(1+C\kappa u)^{6v}-1]\mathbf1_{\{\text{box flagged}\}}$. The joint flag bound gives
$$
 \mathbb E_{\rm aux}(1+C\kappa\beta d)^M
 \le \exp\big(N^4 e^{-c_0c_1\beta^2/2}\big).
$$
The same expectation with the indicator $M>0$ is at most $Ce^{-c_2\beta^2}$ for some $c_2>0$: sum the empty term on the union by the flag bound and sum all nonempty terms by the preceding product expansion. For the discarded subsets of size $s>J$, multiply each term by $(\kappa\beta)^{s-J-1}\ge1$. This yields the following absolute error for the full unnormalized marked integral, divided by the **original** $Z_m$:
$$
 C_j(h')^{-j}\left[
      e^\epsilon-1+\frac{\rho^q}{1-\rho}
      + e^{-c_2\beta^2}(\kappa\beta)^{-J-1}\right].                 \tag{1}
$$
The same bound with $j=0$ controls the physical normalization. For a row normalized by the reconstructed vacuum, once the $j=0$ error is below $1/2$, subtracting the two ratios gives an error bounded by twice the $j=1$ error plus twice the $j=0$ error times the absolute exact row. The original spatially averaged spin contraction has the additional factor $96$.

For any fixed $a>0$ take the integers
$$
 q=\left\lceil (1+3/(Lh'))\,[aN/\beta+10\log N]\right\rceil,
 \qquad
 J=\left\lceil \frac{aN/\beta+10\log N}{\log(\kappa\beta)}\right\rceil .
$$
Use the complete mass-pair sum whenever $J\ge M$. Equation (1) then gives $o(e^{-aN/\beta})$ for each fixed-order normalized row and for both original two-history products. This bound integrates every fine field, including the singular strata. It controls the truncation of the signed observable and leaves the numerical value of its unrestricted gauge integral to be determined. The number of subsets with $s\le J$ can still be large.

## Restoration up to every fixed strict margin below the one-loop coefficient

The earlier October [strict-pole signed comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md) uses the original *unconditioned* fine measure. Let $b_{\rm pole}$ be four times the additive coefficient in [the mass calculation](one_loop_mass.md), converting from $g^2$ to $\beta^{-1}$. Fix $0<b<b_{\rm pole}$. Assume the stated even mesobox tiling with side between $\sqrt\beta$ and $2\sqrt\beta$, $\beta=4\log N/K$ with fixed $K>0$. Keep the actual thermal seam. On its common unmarked event, uniformly for $-b/\beta\le m\le0$, the fine Pfaffian is positive and
$$
 R=I+\lambda D,\qquad D'=DR^{-1},\qquad \operatorname{Re}D'\ge tI,\qquad t=c_b/\beta .
$$
Here $\lambda>0$ is the fixed contact of the cited comparison for this strict margin; $\operatorname{Re}R\ge(1-\lambda b/\beta)I$ on every field. The original absolute vacuum and first-cofactor integrals on the marked event cost at most $Ce^{-c\beta^2}$ and $C\beta e^{-c\beta^2}$, respectively, in the original signed units. No lower bound on $\operatorname{Re}D$ is needed for the following calculation.

For an actual October prefix of product $L$ with $L\ge6\lambda$, the original terminal penalty still obeys $0\le B\le(3/L)I$. Use the positive contact $J=I-\lambda B\ge I/2$. Multiplication in the displayed order gives
$$
 D+B=J(D'+BJ^{-1})R,\qquad
 (D'+BJ^{-1})^{-1}=J(D+B)^{-1}J+\lambda J .
$$
Indeed $JD+ B R=D+B$ and $R=J+\lambda(D+B)$. The identities hold with $B$ replaced by $sB$ throughout $0\le s\le1$. The transformed clamp is accretive on the unmarked event; hence $D+sB$ stays invertible there and its oriented Pfaffian stays positive. Charge compatibility of $B,J$ and the original charged transpose of $D'$ preserve the marked-source ordering.

Apply the contraction proof to $D'$ with penalty $BJ^{-1}\le(6/L)I$. The terminal rank is unchanged. The contraction ratio is at most $6/(Lt+6)$. All inverse and log-trace terms are calculated from the actual original clamp by the displayed inverse identity. Restore $D^{-1}=(D')^{-1}-\lambda I$ with the original coincident-site contact. For the vacuum, division of the two factorizations at $B$ and at zero gives
$$
 \frac{\operatorname{Pf}(C_fD)}{\operatorname{Pf}(C_f(D+B))}
 =
 \det(J)^{-1/2}
 \frac{\operatorname{Pf}(C_fD')}{\operatorname{Pf}(C_f(D'+BJ^{-1}))}.
$$
The sign is fixed by the continuous path starting at $B=0$. Thus $w^{-1}\det(J)^{-1/2}$ multiplies the original clamped vacuum before applying the truncated trace exponential. The first factor removes the original October contact scalar; the second comes from the Wilson contact transformation.

With $\rho=6/(Lt+6)$ the logarithmic relative error on unmarked histories is bounded by $n\rho^{q+1}/[(q+1)(1-\rho)]$ and the fine propagator error by $t^{-1}\rho^q/(1-\rho)$. Use the [exact finite compensating insertion](../reviews/clamped_vacuum_restoration.md) at the original clamp on marked histories when an error below their absolute mass is required. The measured quantities on that set are then exact raw coefficients. The integral of the positive unmarked vacuum divided by the original $Z_m$ is bounded by $1+Ce^{-c\beta^2}$. For fixed $a>0$ take
$$
 q=\left\lceil (1+6/(Lt))\,[aN/\beta+10\log N]\right\rceil.
$$
The absolute vacuum error in signed units is $o(e^{-aN/\beta})$, as are the normalized six-row and two-history errors by the ratio estimate above with exact row bound $C(t^{-1}+\lambda)$. This extends the original-clamp reconstruction throughout the stated strict subpole interval. The finite exceptional sum can need $n$ insertions. The even-box and factor-three hypotheses are simultaneously realizable on $N=6^j$ for sufficiently large integer $j$, using a power-of-two mesobox side in $[\sqrt\beta,2\sqrt\beta]$. Thresholds depend on the fixed strict margin. Neither its endpoint $b=b_{\rm pole}$ nor the unrestricted Ward signs follow.
