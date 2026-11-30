# The two temporal spin closures at signed running mass

Issue #149, Wilson–Majorana B08/C14, input `e56f33f`. Li Botao, human operator. OpenAI Codex, calculation. Use the original spatial side $N$, temporal period $n=N$ or $n=N^6$, and the mass hypotheses of the [signed cofactor theorem](signed_temporal_decay.md). Thus $u=4803/10000$, $0\le b<u$, $-b/\beta\le m\le1/2592$, and $\beta/\log N$ tends to a finite positive limit. The ground energies are measured in fine-lattice units. If $m\to m_*$, the top even and odd physical transfer eigenvalues $\Lambda_+,\Lambda_-$ satisfy
$$
 \liminf_N\beta\left[\log(\Lambda_+/\Lambda_-)-\log(1+m)\right]
 \ge \frac{4803}{10000(1+m_*)}.                                      \tag{1}
$$
In particular at the original test mass $m=-12/(25\beta)$ the lower limit of $\beta\log(\Lambda_+/\Lambda_-)$ is at least $3/10000$. Every odd state then has excitation energy above the even ground diverging in physical units at fixed spatial size.

For $2j$ marked gluino slots on individual sheets, order their times from immediately after the temporal seam and write $g_i$ for the successive gaps, including the wrap gap $g_{2j}$. For the half-sum of antiperiodic and periodic marked coefficients, add the odd-numbered gaps. For the half-difference, add the even-numbered gaps. At zero source order use lengths zero and $n$, respectively. With either resulting length $d$, the absolute integral of that closure combination divided by the physical antiperiodic signed vacuum has the upper bound
$$
 C_{\theta,\eta,\varepsilon}^{2j+1}e^{-\alpha' d}
 \prod_{i\;{\rm source\ slots}}\min(\sqrt\beta,s_i^{1/4}),
 \qquad
 \alpha'=\log\left(1+m+\frac{(1-\theta)u-\eta}{\beta}\right)
              -\frac{\varepsilon}{\beta}.                             \tag{2}
$$
Here $s_i$ is the support size of unit row $i$, $0<\theta<1-b/u$, $0<\eta<(1-\theta)u-b$, and $\varepsilon>0$ is sufficiently small for $\beta\alpha'$ to stay strictly positive. The seam lies away from the two marked clover kernels in the physical Ward application. Half the antiperiodic-minus-periodic difference retains odd parity on the arc containing the seam. At $t=N/3$ in the cubic torus and $m=-12/(25\beta)$ its upper log rate is $-1/5000$ at speed $N/\beta$ for each original row. Keeping only the even long-arc terms in both independent histories changes each original product in signed-vacuum units by a quantity of upper rate $-3/10000$. This controls the discarded parity contribution; the sign of the product retained in the even sector is open.

## An annulus for the auxiliary oriented determinant

Write $d_0=u/\beta$ for the [Neumann threshold](signed_temporal_decay.md#positive-comparison-on-the-fine-lattice), $P$ for the projection onto defective boxes, and $v$ for their number of fine sites. In the Wilson operator multiply the forward temporal hop across the cut by $w$ and its reverse by $w^{-1}$. Let $A_w=D_{m,w}+d_0P$ be the repaired matrix. The two physical spin closures are $w=-1$ and $w=1$. The local Neumann classifications are unchanged by a unitary spin twist on the temporal cut: in each open box crossing it a site phase removes the twist. The fine covariant kinetic form $W$ in the Hermitian estimate takes that same unitary twist. Its diagonal scalar heat upper bound is unchanged by the walk comparison.

Set $\alpha=\alpha'+\varepsilon/\beta$. For $|\log|w||\le n\alpha$, distribute its modulus over the time bonds with real logarithms of absolute value at most $\alpha$, summing to $\log|w|$. This is a diagonal similarity transformation; one may leave its unit phase on the cut. The temporal perturbation from the unitary-twisted operator has norm at most $e^\alpha-1$ since opposite Wilson hops act on orthogonal spin projections. The distributed matrix has Hermitian part at least $H=\theta W+\eta I/\beta$. In particular $\det A_w$ has no zero on this annulus.

For the logarithmic derivative $w\,\partial_w\log\det A_w$ use the uniform distribution of a complex logarithm of $w$ over the $n$ edges. This gives derivative operator norm at most $e^\alpha/n$ in the logarithmic coordinate. The trace formula and dimension $12N^3n$ bound its modulus by $12 N^3\beta e^\alpha/\eta$. Its constant Laurent coefficient vanishes: on the unit circle $A_w$ is accretive and $\gamma_5$-Hermitian. Its real eigenvalues are positive and the nonreal ones come in conjugate pairs, so its determinant stays positive along the circle. Cauchy's coefficient bound for nonzero mode $k$ now has the additional factor $e^{-|k|n\alpha}$. Integrate the Laurent series in the logarithmic coordinate; each nonconstant term is divided by $k$. Uniformly on $|\log|w||\le n\alpha'$,
$$
 \left|\log\frac{\det A_w}{\det A_{-1}}\right|
 \le C_{\eta}N^3\beta\frac{e^{-\varepsilon n/\beta}}
                                  {1-e^{-\varepsilon n/\beta}}=o(1).
$$
The logarithm here is the branch continued from the antiperiodic reference. All annulus estimates are uniform in the fine field. On the two real closures, both auxiliary Pfaffians have their large-positive-mass orientation by accretivity along increasing mass.

## The Laurent coefficient of a marked Dirac border

Give the defect removal a complex parameter $z$ and put $A_{z,w}=A_w-zd_0 P$. For each balanced row and column choice in the [Pfaffian expansion](signed_temporal_decay.md#all-even-source-degrees-with-an-odd-group-at-each-end) use the coefficient with the $j$ marked rank-one updates in $\det A_{z,w}/\det A_{-1}$, i.e. take the determinant of $A_{z,w}$ with those additional updates and extract their multilinear coefficient. It is a Laurent polynomial in $w$ and polynomial in $z$, including at singular matrices. With no marks it is simply $\det A_{z,w}/\det A_{-1}$.

Let $S_t$ be the cumulative number of external rows minus columns from the cut through sheet $t$. For Laurent power $k$, assign the real forward logarithm
$$
 h_t=\alpha'\operatorname{sgn}(k-S_t)
$$
on the bond after $t$. Choose the Cauchy circle with $\log|w|=\sum_{t\;{\rm time\ bonds}}h_t$. The similarity $e^{f(t)}$ distributing these logarithms has $f(0)=0$ and $f(t+1)-f(t)=h_t$ on the internal edges. For this calculation the cut carries the entire mismatch $f(n)-f(0)=\log|w|$. In the bordered determinant expansion every internal defect coordinate carries cancelling row and column factors. Removing the external factors from the distributed minor and applying the Laurent coefficient bound contributes exactly
$$
 |w|^{-k}\exp\left[-\sum_{t\;{\rm sheets}} f(t)(S_t-S_{t-1})\right]
 =\exp\left[-\alpha'\sum_{t\;{\rm time\ bonds}}|k-S_t|\right],
 \qquad S_{-1}=S_{n-1}=0 .
$$
The remaining determinant factor $\det A_w/\det A_{-1}$ is bounded on this circle by the annulus estimate. The inverse Gram bound for the distributed matrix costs $C_{\theta,\eta}$ per internal spin-color coordinate and $C_{\theta,\eta}\min(\sqrt\beta,s_i^{1/4})$ per unit external row. Summing the diagonal updates costs at most $(1+C_{\theta,\eta}|z|d_0)^{12v}$, for every fixed disk in $z$.

For $k$ even, $k-S_t$ is odd on the odd-numbered gaps, and for $k$ odd on the even-numbered gaps. The integer-valued sum in the exponent is bounded below by the corresponding length $d$. Since $|S_t|\le j$ and $d\le n$, it is also at least $d+n(|k|-j-1)_+$. Thus summing all powers of a prescribed parity costs at most $2j+3+2/(e^{\alpha'n}-1)$ times $e^{-\alpha'd}$. This is bounded by a constant per external slot at large $N$. The Pfaffian expansion has total absolute prefactor at most $2^j$ across its row choices.

## Division at the two real Majorana closures

Normalize both auxiliary polynomials by the *same* nonzero antiperiodic auxiliary Pfaffian. Denote their vacuum polynomials by $F_+,F_-$ for $w=+1,-1$, and the marked undivided Pfaffian polynomials by $p_+,p_-$. For either real closure the summed bordered determinant just estimated equals $F_\pm p_\pm$ by the original Grassmann identity. In particular unmarked it equals $F_\pm^2$. Selecting even or odd Laurent powers gives their half-sum or half-difference. No Majorana Pfaffian at a nonreal twist enters the argument.

At $z=0$, $F_-(0)=1$ and $F_+(0)=1+o(1)>0$. The individual unmarked square estimates on each fixed $z$ disk imply $|F_\pm|\le\exp[C(1+d_0v)]$ there. Normalize $F_++F_-$ by its value at zero. The [minimum-modulus circle estimate](signed_temporal_decay.md#a-scalar-minimum-modulus-estimate), rescaled to a circle between radii four and eight, bounds the reciprocal there by $\exp[C(1+d_0v)]$. Its input disk has radius 32. The odd unmarked Laurent estimate for $F_+^2-F_-^2$ supplies $e^{-\alpha'n}$. Division and the maximum principle bound $|F_+-F_-|$ on radius four by $e^{-\alpha'n+C(1+d_0 v)}$. Using a circle in the same range for each $F_\pm$ separately gives bounds for $p_\pm$ on radius four with their row factors and $e^{C(1+d_0 v)}$.

For either choice of sign,
$$
 (F_++F_-)(p_+\mathbin{\pm}p_-)
 =2(F_+p_+\mathbin{\pm}F_-p_-)
   -(F_+-F_-)(p_+\mathbin{\mp}p_-).
$$
The first right-hand term has its required parity length, and the second has the factor $e^{-\alpha'n}$. On a second minimum-modulus circle between radii one and two, divide by $F_++F_-$ and use the maximum principle at $z=1$. The source-dependent price is the displayed product in (2), with the constant per row. The remaining price is $e^{C(1+d_0v)}$, independent of $j$. Hence the original singular physical matrices are included. For the positive auxiliary antiperiodic probability the integrated bound $\mathbb E e^{C d_0v}=1+o(1)$ and $Z_m/Z_{\rm aux}\ge1-o(1)$ follow from the [box forest and defect removal](../reviews/conditional_angular_forest.md). On the $N^3 n$ rectangles each open box can still be chosen with all sides in $[L,2L]$ where $L$ has order $\sqrt\beta$; the conditional price is $e^{-cL^4}$ per specified box. Replacing $N^4$ by $N^3 n\le N^9$ in the union and product bounds preserves these limits. This proves (2).

## Thermal parity and energy

The [thermal parity identity](../reviews/positive_endpoint_parity.md#parity-restriction-in-the-actual-ward-products) gives the odd probability $p_-(n)=(1-Z_{\rm P}/Z_{\rm A})/2$. Applying (2) unmarked gives $p_-(n)\le C e^{-\alpha'n}$. For the two-gluino row, selecting odd parity on the longer arc costs $e^{-\alpha'(n-t)}$; the total row costs $e^{-\alpha't}$ at $t\le n/2$. The same estimates hold at $t\pm1$, and the finite clover norms and spatial volume powers have logarithms $o(N/\beta)$. Telescoping the two Ward histories costs $e^{-\alpha'n}$ at $t=N/3$, up to these factors. Send $N\to\infty$ and then $\varepsilon,\eta,\theta\downarrow0$ to obtain the stated rates.

Take $n=N^6$. The positive transfer gives
$$
 \left(\frac{\Lambda_-}{\Lambda_+}\right)^n
 \le \frac{p_-(n)}{1-p_-(n)}
        \frac{\operatorname{Tr}T}{\Lambda_+}.
$$
Indeed the odd trace is at least $\Lambda_-^n$ and the even trace at most $\Lambda_+^{n-1}\operatorname{Tr}T$. The [one-step trace and singlet-vacuum test](../reviews/positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference) give $\log(\operatorname{Tr}T/\Lambda_+)\le C(1+\beta)N^3$ uniformly on this compact mass interval. The positive canonical fermion block and its inverse in that argument remain bounded per spatial site because $1+m$ is uniformly positive. Dividing by $n$, the resulting error multiplied by $\beta$ vanishes. Taking the same limits proves (1). In particular a mass family with a bounded physical odd excitation above the even ground at *all* sufficiently large cutoffs must satisfy $\limsup_N\beta m\le-4803/10000$ within the bare mass cap: any contrary subsequence lies above $-b/\beta$ for some $b<u$ and has diverging physical energy by (1).

[Exact winding borders and singular-seam test](check_signed_winding.py) · [Unresolved Ward spin ordering](positive_mass_spin_order.md)

## All outgoing October links and observation times

Retain every gauge output of the normalized October history, including the full links at each scale. The transition at fixed fine field is the same for both fermionic spin closures. Thus for any measurable real readout of that entire history with absolute value at most one, the integrated difference of the two undivided vacuum coefficients is bounded by $2C e^{-\alpha'n} Z_{\rm A}$. The pointwise absolute difference of the two *absolute* vacuum coefficients is bounded by the absolute difference of the two oriented coefficients. Normalizing the two absolute measures separately therefore gives total variation distance $O(e^{-\alpha'n})$, uniformly for all choices of readout or retained scales. The convention for total variation distance is the supremum of probability differences over events. This unmarked estimate uses the full winding length $n$.

There is also a bound for conditional marked responses across the entire history. Start the joint fine and October history under the absolute antiperiodic vacuum probability and let $q_-$ be its probability of negative fine Pfaffian. The [forest estimate](../reviews/conditional_angular_forest.md) gives $q_-\le C e^{-c\beta^2}$ on this strip; at positive mass $q_-=0$. Reveal the outgoing links, or any functions of them, in any fixed filtration of finite length. At stage $l$, let $Z_l$ be the conditional mean of the fine Pfaffian sign. Let $B_l$ be the conditional expectation of the absolute marked half-sum or half-difference divided by the absolute antiperiodic vacuum coefficient at the fine input. The latter coefficient is nonzero almost everywhere: in finite volume its Pfaffian is real analytic and nonzero at the flat antiperiodic field throughout this cap, by the free Wilson momentum formula. The first and second processes $1-Z_l$ and $B_l$ are nonnegative martingales. Their expectations are $2q_-$ and at most the right-hand side of (2), respectively, since the absolute vacuum integral dominates $Z_{\rm A}$.

Write $D$ for that right-hand side and choose $K>0$. With probability at least $1-4q_- - 2/K$, **at every revealed stage** the signed vacuum is positive in absolute-vacuum units and the absolute marked conditional response divided by that signed vacuum is at most $K D$. Indeed a first crossing of $1-Z_l\ge1/2$ costs at most $4q_-$ and a first crossing of $B_l\ge KD/2$ costs at most $2/K$. For a nonnegative martingale of terminal value $X$, multiply the conditional expectation at each first crossing by its event indicator; the disjoint integrals sum to at most $\mathbb E X$. This proves the bounds for all stopping choices in the filtration, with no factor for the number of levels. Taking $K=\exp(\gamma N/\beta)$ with arbitrarily small fixed $\gamma>0$ preserves the rate of (2) up to $\gamma$ on the cubic family. At a single original October step the [Lean calculation](../OctoberSignedObservation.lean) gives the undivided exceptional-set bound directly with the published kernel. The cutoff estimates and winding extraction in (1)–(2) use the analytic proof above. [Separate winding review](../reviews/signed_winding_scope.md)
