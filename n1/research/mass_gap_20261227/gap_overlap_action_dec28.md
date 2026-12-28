# The Wilson action of localized low modes at the original overlap cutoff

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Task overlap-adjoint-20261205,
D01.2 input to the Xu U1 construction. Input 392f315f5058926b4dfdc374ff8e4098e627d2b2.
Written proof and [constant checks](check_gap_overlap_action_dec28.py)
in this directory. No change in status.

**Result.** A localized trial of one chirality with small relative
overlap residual costs more than $3.67$ in Wilson action. Two trials of
opposite chiralities cost more than $7.31$ in their **union**, even
when the regions coincide. No smallness of the maximum plaquette
beyond the original closed collar is required. The thresholds in
formula (1) below specify both the residual and the contribution that
can be discarded. The second threshold is large enough for a power
strictly above two in the original strong-plaquette bound of §7 when
its marked-source assumptions apply.

This addresses a local obstruction in controlling the inverse used in
the physical fermionic sources. It proves no continuum spectral
gap. A small singular value of the overlap operator need not produce
two localized trials in a region of the required size.

## 1. Physical setting and quantitative assertion

Use the [finite integral and overlap conventions](gap_lattice_inputs_dec28.md)
§§1–5, the fundamental cap $1/120$ and the adjoint cap
$\varepsilon=1/60$ from
[Gauge §1](../overlap_adjoint_20261205/gauge_weight.md).
Write $T_\mu$ for the four signed adjoint shifts,
$\Gamma$ for chirality and $\gamma_\mu$ for Hermitian Euclidean
Clifford matrices. Put
$$
 W_\mu=1-(T_\mu+T_\mu^*)/2,\quad W=\sum W_\mu,\qquad
 S_\mu=(T_\mu-T_\mu^*)/2,\quad A=\sum\gamma_\mu S_\mu,
$$
$$
 X=W-I+A,\quad B=|X|,\qquad D=(I+XB^{-1})/2.
$$
All Hilbert norms use counting measure. For each trial $\psi$ write
$w=\langle\psi,W\psi\rangle$, $h=\|\psi\|_4^2=(\sum_x |\psi_x|^4)^{1/2}$
with the Euclidean spin-colour norm at each site. A trial here is
nonzero, of one chirality, with its support and nearest-neighbour
edges lifting to a finite subset of $\mathbb Z^4$ without wrap
identifications. For the scalar norm $|\psi|$ this just requires
that extension by zero preserve its scalar nearest-neighbour energy.
The spinor and the operator $D$ themselves are on the unaltered
antiperiodic torus. One can also take a compact trial on the infinite
lattice.

Count each elementary face once in the union of faces incident to a
site in the support of a trial. Let $U_p=\exp(iF_p\cdot\sigma/2)$
in Pauli notation with the principal logarithm. Then $|F_p|\le4\arcsin(1/240)< f=0.016667$.
Keep any subset of the union and let $t$ bound the maximum $|F_p|$
of the omitted faces, with $t=0$ if none are omitted. Write
$F^2=\sum_{\rm kept}|F_p|^2$. We prove
$$
 \begin{split}
 &26\|D\psi\|^2+3t\|\psi\|^2\le 0.01h
       \quad\text{for each trial}\\
 &\quad\Longrightarrow\qquad
 \begin{cases}
 F>5.42 &\text{one trial},\\
 F>7.65 &\text{one trial of each chirality}.
 \end{cases}                                                   \tag{1}
 \end{split}
$$
Only the curvature estimates discard faces. The gauge field, signs
and operator are unchanged. For the unscaled Wilson action
$\sum_{\rm kept}(1-\frac12\operatorname{Tr}U_p)$, multiply $F^2/8$
by $1-f^2/48$ for a lower bound. This gives the two thresholds above.
All decimals specifying inequalities here are rational numbers.

We build on the following calculations of OpenAI Dot, at revision
45ccfa786fcd52f26c6ec7d658556273c7a2aee5 of PR #1070, in the scoped research snapshot.

| Input | Git blob | Use |
|---|---|---|
| [Wilson curvature §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-fixed-cap-sharp-curvature-kinetic-explicit-constants-dec27.md) | 069a247ccf1933de0a69c607376874a74b037f53 | sign and endpoint conventions |
| [Common chiral budget](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-fixed-cap-paired-chiral-duality-action-floor-dec27.md) | 5f01b55dca587e282fd19b35be387c403a6d68aa | orthogonal clover components |
| [Charged radii §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-charged-radius-scalar-spectators-and-rank-one-strong-action-guard-dec27.md) | 969b3eece7bcb65b2e4efabdaa95399b0d011f68 | scope of the marked strong-action estimate |
| [Small cluster payment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-refined-Kato-small-cluster-source-weighted-shell-payment-dec27.md) | fa582596c63b06b1b0d2f912ff085ab419988a1f | local lifts and shell normalization |

Sections 2–6 give a self-contained derivation of (1), including the
constants used from the first two inputs. The proof applies the
continuum Sobolev constant on the **dual** side, with an explicit
lattice error proportional to the maximum of the potential. In the
square of the Wilson error one must distinguish the sign averages
already used by the two chiralities from the residual variance.

## 2. A scalar lattice estimate with a local error

Let $W_0$ denote $W$ on $\mathbb Z^4$ with ordinary scalar shifts.
For any nonnegative finite potential $V$ of finite support and any
finitely supported $u$ we have
$$
 \sum V |u|^2
 \ \le\left(\frac{\|V\|_2}{2\pi\sqrt{2/3}}+
               0.6\|V\|_\infty\right)\langle u,W_0u\rangle .     \tag{2}
$$
Here the coefficient of $\|V\|_2$ is the sharp continuum one for
$-\Delta/2$. The local error is important even in the absence of a
gauge field.

To see this, place a finitely supported scalar source $g$ on
unit cubes in $\mathbb R^4$, constant on each cube centred at a
lattice site. Call the resulting function $G$. With Fourier
measure $dp/(2\pi)^4$ its transform is the periodic lattice
transform of $g$ times $\prod_\mu\operatorname{sinc}(p_\mu/2)$.
For $p$ in the first Brillouin zone and nonzero, put
$a_i=1-\cos p_i$, $b_i=p_i^2/2$. Then
$$
 0\le\frac1{\sum a_i}-\frac1{\sum b_i}
 \le \frac{\pi^2}{24}
$$
since $0\le b_i-a_i\le p_i^4/24$ and
$a_i b_i\ge p_i^4/\pi^2$. The sign of each cross term
$a_i b_j$ is nonnegative. Also
$1-\prod \operatorname{sinc}^2(p_i/2)\le |p|^2/12$
by the cubic lower bound on sine and $0\le\operatorname{sinc}^2\le1$.
It follows that
$$
 \langle g,W_0^{-1}g\rangle\le
 \langle G,(-\Delta/2)^{-1}G\rangle+
                 (\pi^2/24+1/6)\|g\|_2^2.
$$
The inverses here are quadratic forms. Their singularity is locally
integrable in four dimensions. We retained only the first zone on
the continuum side before bounding by the full integral.

The sharp Euclidean Sobolev inequality in dimension four
([Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. 110 (1976), 353–372](https://doi.org/10.1007/BF02418013),
$p=2$, $m=4$) gives
$\int|\nabla v|^2\ge4\pi\sqrt{2/3}\|v\|_4^2$
on the homogeneous completion of compact smooth functions. By
duality the first form on the right is at most
$\|G\|_{4/3}^2/(2\pi\sqrt{2/3})$. Indeed, pair $G$ with $v$ by
Hölder and take the squared dual norm for the gradient norm divided by
$\sqrt2$. Fourier truncation away from zero and infinity gives
exactly the stated inverse form in this norm. Unit cubes preserve the
$4/3$ norm. Set $g=V^{1/2}z$, $\|z\|_2=1$, use
$\|g\|_{4/3}^2\le\|V\|_2$ and $\|g\|_2^2\le\|V\|_\infty$.
Fourier Cauchy–Schwarz against $u$ and the supremum over $z$ prove (2).

Now $u=|\psi|$ satisfies $\langle u,W_0u\rangle\le w$ by the norm
triangle on each unitary edge. In particular $V=u^2$ in (2) gives
$$
       h\le (1/5.13+0.6)w<0.8w.                               \tag{3}
$$
This last crude corollary is used only on the residual in (1).

## 3. A local form inequality for the actual Wilson shifts

Restore **all** faces until §6. At each site and for $\mu<\nu$,
$s,t'\in\{\pm1\}$, put $U=T_\mu^s T_\nu^{t'}$,
$L=T_\nu^{t'}T_\mu^s$. Use $F_{\mu\nu}^{st'}(x)$ for the oriented
logarithm at $x$ with the signs removed. Thus
$UL^*=\exp(st' J(F_{\mu\nu}^{st'}))$ on that site, where
$J(b)$ is the real skew adjoint-colour generator, a cross product up
to an overall sign. Its operator norm is $|b|$. Set
$$
 m(x)=\sum_{\mu<\nu}\mathrm{av}_{s,t'} |F_{\mu\nu}^{st'}(x)|^2,
 \qquad M=\sum_x m(x)|\psi_x|^2.
$$
The average has weight $1/4$. The corner at the opposite end of the
diagonal with both signs reversed uses $L^*U=L^*(UL^*)L$, so its
logarithm is transported by $L^*$. In particular
$\sum_{\mu<\nu,s,t'}\|(U-L)\psi\|^2\le4M$.

Here and below $a=3\varepsilon/2=0.025$ is a coefficient in a
kinetic estimate, independent of the fine spacing $a_N$. Write
$$
 E_s=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu],\quad
 E_o=[W,A],\quad E=E_s+E_o-a W-m/8.
$$
Both $E_s$ and $E_o$ are self-adjoint. The expansion of $B^2$ gives
$I+E_s+E_o+\sum_{\mu<\nu}\{W_\mu,W_\nu\}$. For
$C_\mu=T_\mu^s-I$, $C_\nu=T_\nu^{t'}-I$ the pair form equals
$\frac12\operatorname{Re}
\langle C_\nu C_\mu^* C_\mu\psi,C_\nu\psi\rangle$.
Commuting $C_\nu$ through $C_\mu^*$ costs at most
$\varepsilon(\|C_\mu\psi\|^2+\|C_\nu\psi\|^2)/4$ including the
prefactor. The remaining real product of $C_\nu C_\mu\psi$
and $C_\mu C_\nu\psi$, with the same prefactor, is at least
$-\|(U-L)\psi\|^2/8$ by the parallelogram identity.
Average over the signs and sum. This proves $B^2\ge I+E$
on the whole space. The same estimates give
$$
 N=\sum_{\mu<\nu,s,t'}\|(L-I)\psi\|^2
 =24w-4\sum_{\mu<\nu}\langle\psi,\{W_\mu,W_\nu\}\psi\rangle
 \le 24.1w+M/2.                                                 \tag{4}
$$
For the equality expand $L-I$ in the square and average each shift.

The individual commutators have norm at most $\varepsilon$
by the adjoint collar. Hence
$E\ge-(18\varepsilon+8a+6f^2/8)I\ge-0.501 I$.
For $x\ge-0.501$ the identity
$1+x/2-\sqrt{1+x}=x^2/(2(1+\sqrt{1+x})^2)$ gives a loss of at
most $0.172x^2$. Operator monotonicity of the square root, then
functional calculus in $E$, give $B\ge I+E/2-0.172 E^2$.

For completeness, $R=XB^{-1}$ is unitary and
$RBR^*=\Gamma B\Gamma$ since $X^*=\Gamma X\Gamma$.
The chiral expectation of $W-I+B$ is therefore
$\langle (I+R^*)\psi,B(I+R^*)\psi\rangle/2$.
Use $\|B\|\le 13$ and $\|(I+R^*)\psi\|=2\|D\psi\|$.
The odd term has zero first expectation, so
$$
 (1-a/2)w\le
 -\langle\psi,E_s\psi\rangle/2+M/16+
       0.172\|E\psi\|^2+26\|D\psi\|^2.                          \tag{5}
$$

## 4. Spin, colour and the four signs

Let $C_{\mu\nu}(x)=\mathrm{av}_{s,t'} F_{\mu\nu}^{st'}(x)$
and $C^\pm=(C\pm *C)/2$ in the Euclidean norm on six
unordered planes, including colour. Denote by $c_\sigma$ the
pointwise norm of the projection seen by a spinor of chirality
$\sigma$. Which projection bears which sign depends on $\Gamma$.
The two labels select opposite projections. Define
$$
 d=m-|C|^2\ge0,\qquad
 M_\sigma=\sum c_\sigma^2 |\psi|^2,\qquad M_d=\sum d|\psi|^2.
$$

On a chiral spinor the operator
$-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu J(C_{\mu\nu})$
has norm at most $\sqrt{8/3}\,c_\sigma$. Indeed, on the two
spin components the three complementary pairs of Clifford
generators are equal up to the Hodge signs, by multiplication by
$\Gamma$. In an orthonormal Hodge basis the surviving generators
are $\sqrt2$ times a Pauli triple times $i$, up to a choice of
orientation and signs. To bound the matrix without representation
choices, write a unit spin-colour vector in spin Schmidt form
$(r u,s v)$ with orthonormal $u,v\in\mathbb C^3$ and
$r^2+s^2=1$. The spin basis change rotates the Pauli triple.
For $T_b=iJ(e_b)$ the three Hermitian colour generators,
the sum of squares of all nine real Pauli-colour expectations is
$$
 |r^2\langle u,T u\rangle-s^2\langle v,T v\rangle|^2
        +4r^2s^2\sum_b|\langle u,T_b v\rangle|^2 .
$$
Here $\sum_b|\langle u,T_b v\rangle|^2=1-|u^T v|^2$
by the cross product identity. The diagonal colour vectors have
squares $1-|u^Tu|^2,1-|v^Tv|^2$ and their dot product is
$-|u^Tv|^2$, by the same identity and $u^*v=0$.
Consequently the displayed sum is
$1+2r^2s^2-r^4|u^Tu|^2-s^4|v^Tv|^2-2r^2s^2|u^Tv|^2$.
To see the sharper upper bound $4/3$, let $P$ be the real part of
$r^2uu^*+s^2 vv^*$. It is real positive with trace one, and
$2\operatorname{Tr}P^2=r^4+s^4+
r^4|u^Tu|^2+s^4|v^Tv|^2+2r^2s^2|u^Tv|^2$.
Thus the sum is $2-2\operatorname{Tr}P^2\le4/3$.
Cauchy–Schwarz and the factor $\sqrt2$ give the asserted bound.

For the form of $E_s$, expand
$st'(U-L)=J(F_{\mu\nu}^{st'})L+\mathcal R L$, with
$\|\mathcal R(x)\|\le|F_{\mu\nu}^{st'}(x)|^2/2$.
After multiplication by the Clifford bivector the leading generator
$G$ is Hermitian. Polarize
$\operatorname{Re}\langle\psi_x,G(L\psi)_x\rangle$ into half
the two endpoint expectations minus half the expectation on
$(L-I)\psi$. The other endpoint yields exactly the reversed
corner above. The remainder costs at most $M/2$ after averaging
by the two endpoint arithmetic mean. We obtain
$$
 -\langle\psi,E_s\psi\rangle
 \le\sqrt{8/3}\sum c_\sigma|\psi|^2+ f N/8+ M/2 .               \tag{6}
$$

We next estimate the **square** in (5), using the same expansion
but comparing to the generator on $\psi_x$ itself. In the direct
part of $E_o$, the two contributions of a plane are the averages
of $s F_{\mu\nu}^{st'}$ and $t' F_{\mu\nu}^{st'}$, with signs
and one Clifford generator each. This follows from
$[W_\mu,S_\nu]=-\sum_{s,t'}t'[T_\mu^s,T_\nu^{t'}]/4$.
Their squared colour norms sum to at most the variance of the four
corner values on this plane by Parseval on the sign square. Grouping
the three incident terms at each direction gives coefficients
$J_\nu\in\mathbb R^3$ with $\sum |J_\nu|^2\le3d$.
The norm squared of $\sum_{\nu,b}\gamma_\nu J_{\nu b} T_b$
is at most $2\sum |J_\nu|^2$. In fact, use Cauchy–Schwarz
in $b$, $(\sum_\nu\gamma_\nu J_{\nu b})^2=\sum_\nu J_{\nu b}^2$
and $\sum_b T_b^2=2I$. Even and odd outputs are orthogonal.
Thus the direct part squared is at most
$(8/3)M_\sigma+6M_d$.

## 5. The sign variance in the square error

Let $e_{\mu\nu}^{st'}=st'(U-L)\psi-J(F_{\mu\nu}^{st'})\psi$.
Put $Q=\sum_{\mu<\nu}\mathrm{av}_{s,t'}\|e_{\mu\nu}^{st'}\|^2$.
By the shift term and Lie remainder in §4 and the reversed endpoint,
$$
 \sqrt Q\le f(\sqrt N+\sqrt M)/2,\qquad
 Q\le0.00185w+0.0025M .
$$
For the second inequality use (4), split its square root and apply
$(b+c)^2\le1.1b^2+11c^2$ with $b=f\sqrt{24.1w}/2$.

The constant sign coefficient of $e$ enters the even error through
six unitary matrices. The two single-sign coefficients enter the odd
error through twelve unitary matrices. If $Q_0,Q_1$ denote their
respective sums of squared norms, $Q_0+Q_1\le Q$ by Parseval.
After including $-(aW+m/8)\psi$ in the even error the total error
squared is bounded by
$$
 \begin{aligned}
 12(Q_0+Q_1)+2\|(aW+m/8)\psi\|^2
 &\le 12Q+2.2a^2\,8w+22(6f^2/64)M\\
 &\le0.034w+0.031M .
 \end{aligned}
$$
Here $W\le8I$ and $m\le6f^2$.
Combining the direct bound in §4 and this error by
$(b+c)^2\le1.5b^2+3c^2$ gives
$$
 \|E\psi\|^2\le4M_\sigma+9M_d+0.102w+0.093M.
$$
Insert this into (5) together with (4) and (6). We get
$$
 0.944 w\le\sum V_\sigma|\psi|^2+26\|D\psi\|^2,\qquad
 V_\sigma=0.817c_\sigma+0.33m+0.69c_\sigma^2+1.55d .           \tag{7}
$$
In particular the last coefficient applies only to the variance
*d*. Replacing it by the entire $m$ would lose information important
for the threshold.

## 6. Combining the potentials without duplicating curvature

From now on $V_\sigma$ and its ingredients use only kept faces.
A discarded entry of an oriented face array is set equal to zero in
the **estimate**. The change in $c_\sigma$ is at most $\sqrt6 t$,
that in $c_\sigma^2$ or $|C|^2$ at most $12ft$, and the change in
$m$ is at most $6ft$. Hence the previous $V_\sigma$ on the trial
support is bounded by the new one plus $3t$. We have
$$
 \|V_\sigma\|_\infty\le 0.817(0.041)+1.88(0.041)^2<0.037
$$
since $m^{1/2}\le\sqrt6 f<0.041$. On the full lattice of sites
$\sum m=F^2$, each kept face contributing four quarters.
In using (2), restrict the potential to the support and lift by
zero. Norm bounds on the whole potential still apply.

Write $u_\sigma=\|c_\sigma\|_2$,
$b^2=u_+^2+u_-^2$, $r^2=\sum d=F^2-b^2$.
Pointwise the quadratic part of $V_\sigma$ is
$1.02c_\sigma^2+0.33c_{-\sigma}^2+1.88d$.
By weighted Cauchy–Schwarz its square is bounded by $m$ times
$1.02^2 c_\sigma^2+0.33^2 c_{-\sigma}^2+1.88^2 d$.
Thus the Euclidean norm of the pair of potential norms is at most
$$
 0.817 b+
 0.041\sqrt{(1.02^2+0.33^2)b^2+2(1.88)^2(F^2-b^2)}
 \le0.862 F .                                                   \tag{8}
$$
For $F>0$ the middle expression increases on $0\le b\le F$.
Its slope is bounded below by
$0.817-0.041(2(1.88)^2-1.02^2-0.33^2)/\sqrt{1.02^2+0.33^2}>0$.
The case $F=0$ is direct. For one trial use $0.862F$.
For two use $0.862F/\sqrt2$ for the trial with smaller potential
norm. This step does not compare the spinors or their supports.

If (1) failed, one of these trials would have
$\|V_\sigma\|_2\le 0.862(5.42)$ since $7.65/\sqrt2<5.42$.
Apply (2) and the relative residual hypothesis to (7).
Using (3) gives the contradiction
$$
 0.944w\le
 \left(\frac{0.862(5.42)}{5.13}
       +0.6(0.037)+0.01(0.8)\right)w<0.944w,\qquad w>0 .
$$
This proves (1). In particular a single strong-action event with
two trials can be used even for spatially overlapping left and right
cores with no lower bound on a Jacobian of a small singular value.

## 7. What the action bound pays in the original source law

The following implication spells out the dependence on the marked
source estimates in the last two references of §1. Independently of
those estimates, (1) is deterministic. Fix a physical period, set
$x=\log(1/a_N)$ and use the original normalization
$\beta_N=(3/\pi^2+o(1))x$. Let an anchor have a deterministic
polynomial-in-$x$ ball of possible faces. The original strong
threshold leaves $|F_p|\le t=O(x^{-1/2}S_x)$ on weak faces,
where $S_x=x^{o(1)}$, $S_x^2/\log x\to\infty$, and every strong face
costs at least $c S_x^2/x$ in Wilson action. We use the following
specific marked bound as an input.

* For any list of $k$ distinct required strong faces and lower
  action thresholds with sum $s$, the scalar bound and the bound
  with one positive opposite pair have the factor
  $\exp[-0.97\beta_N s+O(k\log(x(k+1)))]$. The latter retains
  $P(x)(1+\operatorname{dist}(i,j))^{-6+\eta}$
  for the two charged coordinates, for fixed $\eta<2$ and a
  polynomial $P$. The bound is on the original normalized
  **undivided** coefficient with all marks present. On the
  invertible part this bounds the moment of $|K_{ij}|^2$ on that
  event for $K=D^{-1}-I$ under the massless vacuum probability.
  The singular coefficients must remain nonnegative in that use.

Let $\mathcal E$ require the two opposite trials of (1) within the
anchor ball with strong faces kept. There is no bound on the number
of possible trial vectors. By (1) the total strong action in this
ball exceeds $7.31$. Select faces up to first crossing $7.30$.
There are at most $C x/S_x^2+1$ such faces. Rounding down in steps
$1/(\beta_N(k+1))$ leaves sum at least $7.29$ eventually.
The union over choices of faces and thresholds, including the
overhead in the marked estimate, costs $\exp(o(x))$ since the ball
and number of threshold bins are polynomial. Thus for this event
$$
 \mathbb E_0\!\left[{\bf1}_{\mathcal E}|K_{ij}|^2\right]
 \le P(x)a_N^{2.12}(1+\operatorname{dist}(i,j))^{-6+\eta},
 \qquad 2.12<0.97\cdot 3\cdot7.29/\pi^2.                       \tag{9}
$$
The same exponent holds for the probability with the scalar
estimate. For a single trial, use $3.66$ and $3.65$ in place
of $7.30$ and $7.29$, giving exponent $1.06$. The two-trial bound
uses the union once. Multiplication of two separate one-trial
probabilities would not be justified.

In particular, suppose a localized chiral block in the shell
argument of the small-cluster reference has the two trials and
$0<A_C$ and $A_C^{-1}\le (I+K^*K)_{CC}$, or its opposite-chirality counterpart.
Take at most polynomially many assigned blocks per deterministic
anchor with coordinates in a deterministic polynomial ball. On the
invertible part $D+D^*=2D^*D$ gives $K^*=-K$, and
$\Gamma D\Gamma=D^*$ gives $\Gamma K\Gamma=-K$. Thus both
chiral diagonals of $K^*K$ use the same opposite-pair estimate.
Summing the partner coordinate in
(9) is finite uniformly since $6-\eta>4$. Hence the sum of their
inverse traces at that anchor has expectation at most
$P'(x)a_N^{2.12}$. For the specified raw squared majorant
$$
 P''(x)q^2 a_N^4\sum_C\operatorname{Tr}(A_C+q^2 I)^{-2}
$$
use $q^2/(u+q^2)^2\le1/u$ and sum over $O(a_N^{-4})$ anchors.
This gives $\operatorname{poly}(x)a_N^{2.12}$. A first-inverse
shell with factor $a_N^{-3}q$ between two such contributions then
sums to $O(\operatorname{poly}(x)a_N^{0.12}\delta)$ on dyadic
$q\le a_N\delta$. The bound is conditional on this specific shell
majorant. It does not control arbitrary cross terms or remove the
need to prove the physical source decomposition.

For example, to meet (1) it suffices that
$\|D\psi\|^2/h=o(1)$ and $t\|\psi\|^2/h=o(1)$ for *each*
trial. The latter follows from support size $o(x/S_x^2)$.
It also holds for the compact lifts of the small-cluster reference
with $\|\psi\|^2/h\le C(x^{0.001})^4(x^{0.05})^2 x^{0.35}$.
One still needs the opposite chiral lift in the prescribed region.
For a single wider trial or a broad partner this proof gives no
two-trial conclusion. The full low-window bound in D01.2 and the
physical limit and spectral assertions of U1 remain open.
