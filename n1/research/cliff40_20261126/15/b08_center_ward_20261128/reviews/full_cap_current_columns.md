# The full electric–magnetic Gram rate on the Wilson mass cap

Let $V=N^3$, $\beta=4\log N/K$, and use the original normalized four-output Gram $G(t)$ of the two spatially summed electric and magnetic clover spinors, at every separated time covered by the [current-column theorem](forest_current_columns.md). For each fixed $K>0$,
$$
 \limsup_{3\mid N,\,N\to\infty}
 \sup_{|m|\le1/2592,\,t}
 \frac{-\log\lambda_{\min} G(t)}{N\log N}\le3 ,
 \qquad
 \limsup_{3\mid N,\,N\to\infty}
 \sup_{|m|\le1/2592,\,t}
 \frac{-\log c_2(t)}{N\log N}\le3.                                 \tag{1}
$$
The minimum includes complex linear combinations. The previous constants in these units were $18$ on this full cap and $6$ on the October forest interval.

## Triangular realization of the physical differential vertex

Write $F=C_F C_F^*$ for the [canonical Gaussian density](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md), with $C_F$ the annihilation-pair exponential times $(\det B_m)^{1/2}\Gamma(B_m^{-1/2})$. Use $A=\sqrt v\,C_F$, $v$ the spatial Wilson weight, $T=A^*K_\beta A$ on the potential cut, and $S=K_\beta^{1/2}AA^*K_\beta^{1/2}$ on the electric cut. The old potential density factor $M=(vF)^{1/2}$ satisfies $A=M U_0$ with a unitary fiber multiplication $U_0$. Changing that representation conjugates all operators and the physical projector together; equivalently $U_0$ is gauge covariant and preserves the physical space. In particular the local commutator witness and separated norms retain their exact values.

For one canonical source component let $B=A^{-1}vF[\lambda]A^{-*}$, where $A^{-*}=(A^*)^{-1}$. For the annihilator this is $C_F^{-1}c C_F$ and for its creator it is the adjoint row. Let $D$ be the original sum of the outgoing left and incoming right link derivatives at its site. Its electric primitive in the normalized differential vertex is
$$
 \frac1\beta A^{-1}\{D,A B A^*\} A^{-*}
 =\frac1\beta[2B D+(D B)+H B-BH^*],
 \qquad H=C_F^{-1}(D C_F).                                          \tag{2}
$$
Parenthesized derivatives act only on their displayed multiplier. To verify (2), expand the two ordered terms on a smooth vector. The left coefficient derivative is $A^{-1}(D A)$ and the right one is $-(D A^*)A^{-*}$. The real scalar $(D\log v)/2$ in each cancels. Thus only a derivative on the input and local Gaussian coefficient derivatives remain. The prescribed spin matrices and the site, direction and color sums are subsequently applied to (2).

For each of $B$, $DB$, and the odd multiplication $HB-BH^*$ centered at $x$ there are approximations on the ball of radius $k+C$ about $x$, with operator-norm error $C e^{-ck}$ common to the mass cap. The approximations to $B$ also have this error after any single indicated link derivative, including adjunction. Here are the locality details. Write $B_m=(4+m)(I-J)$ with $J$ the sum of the six spatial shifts divided by $2(4+m)$. It has range one and $\|J\|\le3/(4-1/2592)<1$. The binomial series for $B_m^{1/2}$ and $B_m^{-1/2}$ and their product inverse have exponentially small tails in operator norm, also after differentiation. In the differentiated series every term has one finite-rank differentiated hopping on the two fixed bonds, between at most $k$ shifts in the degree-$k$ term. Its trace norm has the same geometric bound with a polynomial factor in $k$. Fixing any larger geometric ratio below one absorbs these factors. Truncation hence confines the differentiated matrix to the stated ball at exponentially small trace-norm error. Commuting a linear canonical row through $C_F$ and its inverse uses these spatial matrix powers and one bounded nearest-neighbor pair shear or its inverse. This gives the asserted approximation for $B,DB$.

For $H$ differentiate the three factors of $C_F$. The scalar log-determinant derivative is one half the trace of $B_m^{-1}(D B_m)$; its truncation above is a bounded scalar depending only on links in the ball. The occupation derivative is the number-conserving quadratic $d\Gamma((B_m^{-1/2})^{-1}D(B_m^{-1/2}))$, and the pair-exponential derivative is a differentiated annihilation pair conjugated by the middle occupation factor. Annihilation pairs commute, and their differentiated coefficient comes from the two specified bonds. The conjugation multiplies its two one-particle rows by bounded powers of $B_m$. Each resulting coefficient matrix has uniformly bounded trace norm and an exponentially small trace-norm truncation error. The CAR bounds the number-conserving quadratic and the pair operator by the trace norm of their coefficient, up to the fixed factor in the pair convention. The undifferentiated scalar determinant cancels. Thus $H,H^*$ are even local approximants in this sense, and their bounded products with $B$ give the stated odd approximants. These estimates also follow from the single-hop derivative of the pinned Fock-frame proof with the indicated finite-range series retained.

For each output let $Q^E$ denote its spatially summed normalized electric differential vertex. For any smooth vector $u$ of the full gauge/Fock space,
$$
 \|Q^E u\|+\|(Q^E)^*u\|
 \le \frac C\beta\left(\sqrt V\|u\|
       +\left[\sum_{D\;\mathrm{marked\ link\ derivatives}}\|Du\|^2
                              \right]^{1/2}\right).                  \tag{3}
$$
Decompose the preceding approximants into their successive differences of range $k+C$; the coefficient and required derivative norms are $C e^{-ck}$. At fixed $k$, color the overlap graph of these translated balls with $C(1+k)^3$ colors. Identical sites with different direction and color derivatives only cost a constant. In a disjoint color class distinct odd rows and their formal adjoints anticommute, including rows $B D$, since the link derivatives and multipliers in different supports commute and the canonical modes are disjoint. On smooth vectors the anticommutator quadratic form of the class sum is the sum of the local squares in both orders. Each local derivative row and its adjoint cost at most $C e^{-ck}(\|Du\|+\|u\|)$, by the coefficient derivative estimate. The bounded odd rows obey the same bound without $D$. Sum the classes and then sum the exponentially decreasing bounds with their polynomial factors. This proves (3), including its formal-adjoint version. Its use below is on the smooth thermal eigenvectors and the graph domains specified by the source-column proof.

## The thermal and energy-domain bounds

Let $W$ be the polar unitary of $K_\beta^{1/2}A=W T^{1/2}$. For each derivative put $L=A^* D A^{-*}$ and $H_D=S^{-1/2}[D,S]S^{-1/2}$. Convolution commutes with $D$ and, on positive transfer eigenvectors, $W L W^*=S^{1/2}D S^{-1/2}$. In the full kinetic energy basis
$$
   (W L W^*-D)_{rs}
    =-\frac{\sqrt{\lambda_r}}{\sqrt{\lambda_r}+\sqrt{\lambda_s}}
           (H_D)_{rs},\qquad
   W^*H_D W=(D\log v)I+H+H^*.                                       \tag{4}
$$
The first equation follows by canceling the eigenvalue difference against the square-root difference. The second is the polar congruence of $K_\beta^{1/2}(D(AA^*))K_\beta^{1/2}$, using (2). The multipliers are bounded at fixed cutoff, with $\|H_D\|\le C(1+\beta)$ uniformly in volume. Write $\rho=T^N/\operatorname{Tr}_{\rm phys}T^N$. On the physical thermal columns $\operatorname{Tr}\rho |D\log v|^2\le C\beta$, since each of the fixed incident face derivatives of its real quaternion component is bounded by $C\sqrt{1-q_P}$. The [fixed-mass spatial defect estimate](fixed_negative_magnetic_slice.md#uniform-transfer-energy-and-the-prescribed-physical-time) holds uniformly throughout the cap. On the kinetic cut each bond has $\mathbb E d^2\le C\beta$ for its dimension $d$: use the physical bound on $\min(d,d^2/\beta)$ up to $d=\beta$, and the full-cap $O(1/\beta)$ clipping estimate for $(d/\beta)^2$ above $\beta$, as in the same proof. Hence its kinetic input has mean squared derivative $O(\beta)$. In the first equation of (4) the entrywise multiplier has modulus at most one, so the squared norm of its difference on each input eigenvector is bounded by the squared norm of the corresponding column of $H_D$. Sum with the physical thermal weights, and use the second equation. Since $D-L=(D A^*)A^{-*}=(D\log v)I/2+H^*$, one obtains $\|D\rho^{1/2}\|_2\le C\sqrt\beta$ in this triangular potential representation.

For the three fixed test operators $g=f,A_\alpha,fA_\alpha$ of the [local witness](complete_commutator_propagation.md), conjugation by $U_0$ expresses each test as $C_F^* g_{\rm loc} C_F^{-*}$, where $g_{\rm loc}=M^{-1}g_{\rm old}M$ is the finite scalar or linear canonical polynomial of degree at most eight in the gauge links used there. These test operators and their single-link coefficient derivatives are uniformly bounded. For the derivative, use directly the finite-word coefficients and the one-particle conjugations of $C_F^*$, with the convergent series above; a derivative at any bond has the same bound. Thus for $g$ one of these tests or $I$, (3) gives
$$
  \|Q^E g\rho^{1/2}\|_2+\|(Q^E)^*g\rho^{1/2}\|_2
                          \le C\sqrt{V/\beta}.                       \tag{5}
$$

For use with two omitted columns write $Y=\log(C_T/T)$, $Y_{\rm kin}=WYW^*$, and $H_K=\log(\lambda_0^{3V}/K_\beta)$, with $C_T,\lambda_0$ as in the [first-degree form estimate](forest_current_columns.md#a-first-degree-energy-form-for-two-omitted-columns). For $0<\delta<1/2$ let $\kappa=1/2+\delta$. On finite kinematic transfer sums,
$$
 \|Q^E u\|+\|(Q^E)^*u\|
 \le C_\delta\sqrt V\|(1+Y)^\kappa u\|
                +C\beta^{-1}\|(1+Y)u\|.                             \tag{6}
$$
To check the full square sum in (3), the kinetic angular derivatives obey
$\sum_D\|D w\|^2\le C V(1+\beta)^2\|w\|^2+C\|H_K w\|^2$: the link Casimirs satisfy $d_e\le C(1+\beta+h_e)$ with commuting $h_e\ge0$ summing to $H_K$. The same source form comparison gives $\|(1+H_K)w\|\le C\|(1+Y_{\rm kin})w\|$. In (4) restrict the input to a unit interval $j\le Y_{\rm kin}<j+1$. The geometric-series factorization of the scalar multiplier in the cited first-degree estimate gives operator norm at most $C\|H_D\|$ on the interval with all outputs. Combining the $O(V)$ derivatives costs $C\sqrt V(1+\beta)$ in square sum there. Sum the unit input intervals by Cauchy–Schwarz with $\sum_{j\ge0}(1+j)^{-2\kappa}<\infty$. The uniform multiplier bound on $D-L$ costs $C\sqrt V(1+\beta)\|u\|$. Substitute into (3) to obtain (6). These arguments apply to the original smooth test columns by the same finite spectral truncations and graph-norm closure as in the cited form proof.

## Retaining the nonzero current on both thermal arcs

Take a unit complex direction $(a,b)$ and use $Q=aQ^E+bQ^B$. If $|a|$ is sufficiently small, sum the two lower canonical magnetic rows and their adjoints at spatial momentum zero. Their positive thermal transition weight on $|\log(\lambda_r/\lambda_s)|\le\log A_m$ is at least $cV/\beta$ by the [uniform magnetic band](magnetic_bandwidth_scope.md); the two thermal orderings together give exactly the weight $w_r+w_s$ of that proof. On the same interval the total electric column norm is at most $C\sqrt{V/\beta}$ by (5). The triangle inequality therefore gives a positive multiple of $V/\beta$ in squared norm for $Q$ there, uniformly for $|a|\le a_0$ with some fixed $a_0>0$. Restoring propagation costs at most $A_m^N$ in the denominator, giving zero upper rate in (1) in these directions.

For $|a|>a_0$, use the original real commutator witness with its phase rotated by $a/|a|$. Its scalar expectation is at least $c|a|\beta^{-3}$. For the three fixed tests above the thermal sum of the first inverse-transfer moment is bounded uniformly on the complete cap: in the old frame the middle test $g_{\rm loc}$ is a finite supported polynomial, and its relative half-convolution differences have mean square $O(1/\beta)$ by the [full-cap kinetic-shift bound](fixed_negative_magnetic_slice.md#uniform-transfer-energy-and-the-prescribed-physical-time). This inverse moment and the thermal energies are unitarily invariant under the present change of frame. For each unit input interval in $Y$, retain outputs within its $J$-enlargement. The omitted ordinary thermal column norm is $C e^{-J/2}$, and the omitted norm with a weight $(1+Y)^q$ is $C_q V^q e^{-J/2}$ for $0\le q\le1$ and $J$ comparable to $\log N$. For completeness, split inputs at $Y_s=M_1 V$ with $M_1$ large. Below that threshold and at output increase $u\ge J$, $(1+Y_s+u)^{2q}e^{-u}\le C_q V^{2q}e^{-J}$. Multiply by the uniformly bounded integrated inverse moment. Above threshold use the fixed-word individual polynomial inverse estimate in (7) of the original commutator proof and the thermal moment $\sum_s w_s e^{Y_s}\le e^{CV}$. For decreasing outputs interchange the indices, paying $e^{-NJ}$ in their thermal weights and using bounded test adjoints. This proves the stated tails, allowing the fixed unit-bin offsets.

In (7) of the [two-tail current comparison](forest_current_columns.md#both-truncations-in-the-witness), terms with one omitted column cost at most $C\sqrt V e^{-J/2}$ by (5) and the bounded magnetic vertex of norm $C\sqrt V$. The two-omitted-column term uses (6) on one omitted column and the ordinary norm on the other; the magnetic part again has norm $C\sqrt V$. Its absolute error is at most $C_\delta[V^{1+\delta}+V/\beta+\sqrt V]e^{-J}$. Fix any $\eta>0$, take $0<\delta<\min(\eta/3,1/2)$ and $J=\lceil(3+\eta)\log N\rceil$. Both errors are $o(\beta^{-3})$ since $V=N^3$. Thus the retained scalar witness has size at least $c a_0\beta^{-3}/2$. The [two-arc rectangle estimate](sharper_current_window.md) then gives a separated quadratic form at least a fixed multiple of $\beta^{-6}e^{-N(J+1)}/[V(2J+2)]$. The four output adjoints cover both thermal orientations for complex source directions by exactly the relabeling of the earlier current-column theorem. Taking the logarithmic upper limit and then $\eta\downarrow0$ gives (1). The full four-output source for $c_2$ has direction $(1,1)$, with its fixed normalization.

For the [two independent original Ward products](two_transition_ward_band.md), a joint cutoff $|E_1|+|E_2|\le a\log N$ with any $a>18$ now gives
$$
 \limsup_{3\mid N,\,N\to\infty}\frac1{N\log N}
   \log\sup_{|m|\le1/2592}
   \frac{|P-P^{[a\log N]}|+|\widehat\delta-\widehat\delta^{[a\log N]}|}
        {c_2(N/3)^2}\le6-a/3.                                       \tag{7}
$$
Indeed the two reflected open-kernel norms at displaced times cost only a polynomial, and (1) costs at most $6$ after division by $c_2^2$ on this scale. The joint omitted transitions cost $-a(1/3-\epsilon)$ for every fixed $\epsilon>0$ by the four choices of time shifts. This yields (7) as $\epsilon\downarrow0$. The remaining sign depends on the retained actual electric, magnetic and mixed entries.


On the [original October forest interval at $K=1$](../sparse_center_current.md), the signed unnormalized omission from restricting to total center disagreement area at most $L N$ has logarithmic upper rate $-7L/2$ on speed $N\log N$, for the vacuum and the relevant cofactors. Thus $N$ faces suffice for relative Gram error of upper rate $3-7/2=-1/2$, uniformly on complex source directions. For both independent-history Ward products, retaining $2N$ faces in each history gives a relative error in $c_2(N/3)^2$ units of upper rate $6-7=-1$, with each restricted vacuum normalized as in that source. The genuine unrestricted adjoint fields and retained lifts remain integrated.

[Exact triangular and CAR checks](check_full_cap_current_columns.py)

## Physical-time derivative estimates without a spatial-volume loss

For every spatial Fourier wave at unit site modulus the proof of (3) is unchanged, and the two magnetic canonical rows have mean squared norm $O(V/\beta)$ from their clover anticommutator. Equation (5) with $g=I$ now yields for every normalized electric–magnetic source direction and all four original outputs
$$
   V^{-1}\sum_{\alpha,i,j\;\mathrm{spin\ outputs\ and\ physical\ states}}
          (w_i+w_j)|(Q_\alpha)_{ij}|^2\le C_Kg^2 .                   \tag{8}
$$
The separate two orderings use $Q_\alpha$ and $Q_\alpha^*$ respectively. The complete actual two-step mark is $TQ_\alpha T$, so on disjoint cuts the time factors reduce exactly to $w_j(\lambda_i/\lambda_j)^t$. At spin projections or directed mixed entries, Cauchy–Schwarz at fixed labels bounds total spectral variation in the symmetrized weights $w_i+w_j$ by (8). Consequently all disjoint electric, magnetic and mixed spin-plane entries at every spatial momentum are at most $C_Kg^2$ throughout the *whole* mass cap.

With $d=\min(t,N-t)>0$ the ratio of each thermal weight to $w_i+w_j$ is at most $e^{-d|E|}$, where $E=\log(\lambda_i/\lambda_j)$. For each integer $k\ge1$, real interpolation on the disjoint interval therefore satisfies
$$
  |\partial_t^k G_{\sigma,XY}(t,\boldsymbol p)|
   \le C_K g^2\left(\frac{k}{e d}\right)^k ,
  \qquad
  |\partial_0^c G_{\sigma,XY}(t,\boldsymbol p)|
   \le \frac{C_Kg^2}{e(d-1)}\quad(d>1)
$$
for $X,Y$ electric or magnetic. For the first bound maximize $u^ke^{-du}$ over $u\ge0$. For the centered difference bound use $|\sinh E|\le |E|e^{|E|}$ and the two disjoint neighbors. The [exact spin-plane dictionary](../physical_period/positive_mass_spin_order.md) writes $c_i$ as bounded linear combinations of these entries, and $s_i,\tau_i$ as bounded combinations of their centered differences. It follows at $t=N/3$ that $|P|\le C_Kg^4/N^2$ and $|\widehat\delta|\le C_Kg^4/N$ uniformly on the signed mass cap.

There is also a finite-cutoff version of the joint-tail estimate independent of the charged comparison on the displaced arcs. Sum the positive variations of the two independent histories in (8). For a row evaluated at $N/3$ or either neighbor, $d\ge N/3-1$. The omitted terms of both products satisfy
$$
    |P-P^{[L]}|+|\widehat\delta-\widehat\delta^{[L]}|
                  \le C_K g^4 \exp[-(N/3-1)L],\qquad L\ge0 .         \tag{9}
$$
For $b_N$ of the joint-band note this gives a relative upper bound $C_K e^L\exp[-N(L-2\log A_m)/3]$ in $b_N^2$ units. Each restricted sum retains the original electric leaves, complete temporal ordering, centered-difference neighbors, and independent vacuum normalizations.

## Uniform tightness of the complete ordered electric spectrum

Write $\nu$ for the positive measure in (8), including its factor $1/V$ and its fixed source direction. The original electric part itself, and therefore the full two-plane measure, obey
$$
 \lim_{L_0\to\infty}\limsup_{N\to\infty}
  \sup_{|m|\le1/2592,\,\boldsymbol p,\,|a|^2+|b|^2=1}
 g^{-2}\nu\{\,|\log(\lambda_i/\lambda_j)|>L_0\,\}=0 .              \tag{10}
$$
This is control of the *unpropagated* two-order transition weights. In particular it holds with no suppression by a positive time separation.

For an electric primitive in (2), conjugate by $A^{-*}$ on the left and $A^*$ on the right. Write $L=(vF)^{-1}vF[\lambda]$, so $L=c^*$ on a creator and $L=F^{-1}cF$ on an annihilator. The exact middle row is
$$
  J=\frac1\beta\{2L D+(D\log v)L+[F^{-1}(D F)]L+(D L)\}.           \tag{11}
$$
Indeed $J=\beta^{-1}(vF)^{-1}\{D,vF L\}$, and the derivative on its input occurs twice. The braces on the displayed right side simply group the four terms. The Gaussian tangent $F^{-1}(DF)=C_F^{-*}(H+H^*)C_F^*$, with $H$ from (2), is even and has bounded scalar and trace-norm quadratic coefficients. Conjugation of these degree-two operators by a Gaussian uses bounded one-particle row matrices, including its possible scalar contraction bounded by the coefficient trace norm. The same convergent hopping series as for (2) gives finite gauge-polynomial approximants to $L$, $D L$ and the Gaussian tangent times $L$, supported within radius $k+C$ and with scalar, canonical row or trace-norm coefficient error $C e^{-ck}$. The linear row approximation also has this error after taking its single derivative. Concretely products of a trace-class quadratic and a linear row can be retained as products of those factors; telescoping costs the separate trace and row norms. For conjugation of all localized factors, truncate each one-particle power at radius $k$ and its differentiated series at degree $k$; a fixed number of factors increases the support radius only by a fixed multiple. Use the same row approximation in both occurrences of $L$ in (11). Keep the plaquette force $D\log v$ exactly.

Let $J_k$ be the resulting finite differential polynomial and $Q'_k=A^* J_k A^{-*}$, summed over the original site wave, color, spin and directions. In each thermal squared column the approximation error, summed in both orders and divided by $V$, costs at most $C e^{-c'k}/\beta$. Indeed when converting the difference in (11) back to the triangular representation, $A^* D A^{-*}=D-(D\log v)I/2-H^*$. The scalar contribution from $2(L-L_k)D$ cancels the retained $(D\log v)(L-L_k)$ exactly. The derivative coefficient error and the remaining multiplication coefficient errors are exponentially small and exponentially local, also for the adjoint derivative. To apply the coloring proof of (3), use their successive finite-range truncations at radii $C(k+j+1)$, $j\ge0$. For the initial block their bound is $C e^{-ck}$; for the successive differences it is $C e^{-c(k+j)}$ by the convergent product expansions. Equivalently, bound each product tail by summing its exponential-degree series over multi-indices with at least one degree $\ge k$. The polynomial overlap cost is absorbed by decreasing the exponent. Apply $\|D\rho^{1/2}\|_2\le C\sqrt\beta$ as above. This proves the error bound uniformly in the tested spatial phase.

For each fixed $k$ take the relative half-convolution $X_k=K_\beta^{-1/2}J_k K_\beta^{1/2}$. Its per-site local squared thermal norms in both orders on the electric cut are at most $C_k/\beta$. Here are the estimates for the differential and force terms. The derivative commutes with $K_\beta$ and preserves its input representation dimension on each of its two bonds. Each finite gauge-polynomial coefficient has finitely many spin shifts. For any fixed shift the squared half-convolution ratio in either direction is bounded by $C_k(1+d_{\max}/\beta)^{C_k}$, where $d_{\max}$ includes both derivative bonds, all shifted bonds and the harmless fixed shift offsets. Restricted to these dimensions, the derivative norm is at most $C d_{\max}$, before or after the fixed shift. Orthogonality of input and output sectors for each shift then reduces the squared norm, before division by $\beta^2$, to the expectation of $C_k d_{\max}^2(1+d_{\max}/\beta)^{C_k}$. This is $O_k(\beta)$: below $d=\beta$ use $\mathbb E[d^2\mathbf1_{d\le\beta}]\le C\beta$, and above it use the fixed higher-power clipping bound from (4) on the bond attaining the maximum. The finitely many offsets do not affect these bounds. For the force, $(D\log v)/\beta$ is a fixed linear combination of bounded transported spatial elementary-plaquette imaginary components. Its squared thermal expectation on the electric cut is $O(1/\beta)$ by the proof transferring the sum of their squares from the potential cut in the [magnetic row bound](fixed_negative_magnetic_slice.md#uniform-transfer-energy-and-the-prescribed-physical-time). Multiplying by a bounded gauge/canonical coefficient preserves this estimate. The relative half-convolution correction of this product has squared norm $O_k(1/\beta)$ by the same finite-shift bound with its ratio minus one. The two remaining terms in (11) have uniformly bounded finite coefficients before their $1/\beta$. Disjoint local odd differential rows, including their relative half-convolutions, still anticommute on the finite-spin core; coloring their fixed gauge and fermion supports gives
$$
       V^{-1}\omega_S(X_k^*X_k+X_kX_k^*)\le C_k/\beta .
$$
All tests with $J_k$ are finite spin shifts with polynomial growth, including the differential. Thus the inverse-domain identification (11) in the magnetic note applies on every physical kinetic eigenvector, since the range of $K_\beta^{1/2}A$ is in the domain of these local polynomial shifts. For the unbounded $Q'_k$ the same matrix-element identity follows on smooth transfer eigenvectors by $Y^* X_k=Q'_k Y^*$, $Y=K_\beta^{1/2}A$; no operator norm of the unpadded differential row is used. It gives the thermal moment with weights $w_j\lambda_j/\lambda_i$. Repeat with the formal adjoint of the original physical row: the four electric spin outputs are closed under adjunction up to the original fixed coherent spin matrix and opposite spatial phase. Equivalently apply the same construction to its creator and annihilator primitives with $D^*=-D$. The repeated bound controls the opposite tail in weights $w_i\lambda_i/\lambda_j$.

On $\lambda_j/\lambda_i>e^{L_0}$, $w_i+w_j\le2w_j$. Split the row into its approximant and error, use its inverse thermal moment for the former and its whole two-order mass for the latter. On $\lambda_i/\lambda_j>e^{L_0}$ use the adjoint construction. The resulting upper bound on the electric tails in (10) is $C e^{-c'k}+C_k e^{-L_0}$. First fix $k$, then let $L_0\to\infty$ and $k\to\infty$. The magnetic part has the same tightness by its original inverse-moment proof. Cauchy–Schwarz and finite polarization cover arbitrary mixed orders and complex plane directions.
