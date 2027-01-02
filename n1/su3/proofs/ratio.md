# A ratio in the original measure on a short torus

OpenAI Codex, 2027-01-01. Use the estimates of
[the separated window](../../research/overlap_adjoint_20261205/overlap_schedule_ratio_dec26.md)
and [the flat forms, (12)–(20)](../../research/overlap_adjoint_20261205/overlap_short_distance_dec25.md)
with [tangent](tangent.md) and the two actual histories there.
This comparison is at zero mass. It uses a real fit stopped
at level $s$ and the positive microscopic marginal.

## 1. Statement and division

Let $n=n_N$, $\mathsf b=\beta_N$ so the action coefficient before
the collar shift is $\mathsf b-6\kappa$. Fix smooth nonnegative
nonzero $f,g$ supported on disjoint compact sets in the unit
ball. For each of the six bare fields of tangent §1 use the sum
over sites $u$ against $f((u-z)/r)$ or $g((u-z)/r)$, with a
common center and periodic copies. Write $\mathcal R_{n,\mathsf b}(r)$
for $-4$ times the ordered $+,-$ expectation divided by
$\sum_\mu\langle\mathsf A_\mu(f)\mathsf A_\mu(g)\rangle$.
This refers entirely to the microscopic measure.
Fix a side factor $B$ and suppose
\[
 b_s^2\le n_s\le B b_s^2,\quad q-s\ge y_s(\log y_s)^{18},
 \quad K=\lceil\sqrt{\log y_q}\rceil,\quad t=q+2K<N,
\]
with constant index and ratio on $[q-K,t]$. Then
\[
 \left|(\beta_q/\mathsf b)^2\mathcal R_{n,\mathsf b}(M_{q,N})-1\right|
                    \le C S_{y_q}^{-1/2}.                          \tag{1}
\]
Only the side hypothesis is needed for
$|\log(e^{-u_s}\mathcal Z)|\le C'_j y_s V_s$.

For that bound apply vacuum §§1–2 with the free projection of
orders §1. There are 16 plus coordinates per mode, and the
free compression has singular values $\ge c_j|p|$. The site
square sum and averaged log loss are bounded by $C_j$ by the
four-axis AP shell estimate. On the ball of link chords below
$y_s^{-1}$ the projection perturbation costs $C'_j/y_s$ and
the graph perturbation $C'_j n_s^2/y_s$. All selectors succeed.
Choose $h_s$ above the perturbed site cost by the weight and
delay choices in orderstep §1. With $V_s\le C_B(1+\log y_s)^{16}$
the relative error from the graph displacement and regular
exponent is $\le \exp[V_s(C'_j/y_s+w_s)]-1\le1/2$.
The paired determinant costs at most $C'_j V_s$ in logarithm,
the Haar mass is at least $(c y_s^{-8})^{4V_s}$ and the
remaining real price costs $C'_j y_s V_s$. Off the ball use
positivity after tag integration. The full anchored and packing
bounds of orderstep §2 give the other inequality exactly as
in vacuum §1. This also covers a stop at the bare level.

## 2. From a microscopic profile to a window

Write $R_l=M_{q,l}$ for $l\ge q$ and
$p_l=\exp(C(1+\log\log y_l)^3)$, increasing $C$ finitely often.
For each prescribed $\epsilon>0$, after delay
\[
 y_l=y_q+\frac{33}{4\pi^2}\log R_l,\qquad
 b_l\le C b_q(1+\log R_l)^2,\qquad p_l\le p_q R_l^\epsilon
\]
by differentiating $\log p_l$ in $\log R_l$.
For a unit orientation $v_q=v$ put
$v_{l+1}=\Lambda_l^{-1}v_l$ with (1) of tangent.
The normalized insertion has bare coefficient
\[
              R_N^{-1}v_N f((u-z)/R_N).                          \tag{2}
\]
Use $g$ independently for the second. Since $\|v_l\|\le
R_l^{.01}$ by choice of ratios, the following estimates have
no constant to the power of the full history length.

Use the full rooted norm of profiles §1 with two moments,
six derivatives, retaining absolute scalar costs upon extraction
and leaving the extracted scalars outside. Let $B_l^o$ be the
single array and $E_l$ its supremum error from
$R_l^{-1}H_l^o v_l f((R_l o-z/R_N))$. The origin here follows
the centered cells, so the argument equals
$(a_l o-a_N z)/a_q$. On a parent the profile varies by at
most $C/R_l$. The constant returns exactly by tangent (1).
Using (3) there before dividing by the two weights at the common
incoming weight and then reducing it gives
\[
 E_N=0,\qquad E_l\le L^{1.01} E_{l+1}
       + C_j L R_l^{-1} R_{l+1}^{-.99} K(j) h_{l+1}^2.
\]
Here $L=L_{l+1}$ and $K(j)$ is the column bound. The forcing
is $\le p_q R_l^{-1.9}$ including the one-step weight and ratio
in $p_l$. Multiply by $R_l^{1.8}$ and sum with factor $L^{-.79}$.
Thus $E_l\le p_q R_l^{-1.8}$ and
$\sup_o\|B_l^o\|\le p_q R_l^{-.9}$.

The joint connected array starts at zero. In the two tree sums
of profiles §3 use an output cover reserve and a distinguished
root. The two marked inputs give at most $p_l$ times their
suprema by orderstep §2 and the root hit conversion of columns
§2. The support joins the projected profile sites a distance
at least $cR_l-C$ apart. Its cover therefore provides a gain
$\min(1,C e^{-c R_l^{.95}/b_q})$ using the bound on $b_l$.
This holds also on negative mask terms. Before this gain its
supremum $D_l$ including new joint scalars is bounded by
$L^{1.01}D_{l+1}+p_q R_l^{-1.7}$.
Hence $D_l\le p_q R_l^{-1.6}$, and one can restore the gain
on the last step. Sum over $\le C R_l^4$ roots and levels at
cost $p_q$ using $e^{-u}\le C u^{-10}$.

Below $q$ use the sum over roots. The single input factor is
then $C_j L^{-3}\le L^{-2.9}/2$ since each child is counted
once. On a joint input add $p_q$ times the product of the two
single sums. Multiplying by $M_{l,q}^{2.9}$ gives homogeneous
factor $1/2$ and a forcing bounded by $p_q L^{2.9}M_{l+1,q}^{-2.9}$
with the one-step loss absorbable in $p_q$. Both array sums and
each new scalar increment are thus bounded by
\[
                         p_q M_{l,q}^{-2.9}\quad(s\le l<q).         \tag{3}
\]

## 3. Changing the start of the marked calculation

Start regular matching pairs at $t$ while keeping the entire
unmarked history. Recompute the unit readings and orientations
through $q$ as in §2. Use a tilde for this comparison. At equal
readings the difference of two normalized columns contracts
by $C_j(1+K(J_l))/L\le L^{-.9}$ in the divided norm by
tangent (3) and the inverse bound two. The normalization matrix
difference has the same estimate before division. The initial
cost and all single weight conversions on this window fit $p_q$.
Expanding the difference of inverse products one factor at a time gives
\[
 \|H_l-\widetilde H_l\|+\|\Lambda_l-\widetilde\Lambda_l\|
     +R_l^{-.01}\|v_l-\widetilde v_l\|\le p_q M_{l,t}^{-.9},
\]
omitting the matrix at $t$. Subtract the profile error recursions.
The forcing gains $M_{l+1,t}^{-.9}$ and the initial error costs
$p_q R_t^{-1.8}$. Multiplication by $R_l^{1.5} M_{l,t}^{1/4}$
gives factor $L^{-.24}$. Including the constant part gives
$\sup_o\|B_l^o-\widetilde B_l^o\|\le
p_q R_l^{-.9} M_{l,t}^{-1/4}$. On joint differences use one
such factor in the product and the same multiplication. Restore
the exponential on the last step. Since
$M_{l,t}^{-1/4}=R_l^{1/4}R_t^{-1/4}$, summing as in §2
costs $p_q R_t^{-1/4}$, also on the omitted part above $t$.
Below $q$ (3) keeps this factor. Hence changing the start and
dropping the continuation below $q-K$ in the total joint scalar
costs at most $p_q(R_t^{-1/4}+L^{-2.9K})$.

## 4. The projected functional and the raw answer

On $[q-K,t]$ use flat quadratic forms with absolute exponential
weights on their slot distances, realized on short lifts with
the good mask and their actual projections. Take a common rate
smaller than the minimum of the orders §3 recovery list at this
index. Each step uses at most $2/L$ of the incoming displacement
apart from new ends and rounding. On the window $y_l\asymp y_q$,
$|y_l-y_q|\le C K\log L$, and $n_l\ge3^{q-K-s}$. Indeed
$y_q\le y_s+C(q-s)(1+\log\log y_q)^{.1}$ by delay, whence
$\log y_q=o(q-s)$. Thus length cuts at $c b_l$ and lift errors
cost below $y_q^{-1}$ after the allowed powers.

At flat field each connected chain of one or two quadratic
forms is quadratic or scalar. Its two open ends and every
contraction have finite sums by orders §2 and occupied §2.
In the integrated chain, a further vertex, flag, wave, omitted
tail or variation of the argument of an end costs
$p_q y_q^{-1/2}$ relative to the product of the model norms,
by the distinguished sum of columns §2 and orderstep §2.
In particular the variation through six derivatives costs
$p_q t_l$ before absorbing $S_{y_l}$ into the polynomial.
The full flat chain is independent of the tree tag, so its
covariance over tags vanishes. A negative mask retains its flag.
An incoming error costs $p_q$ times its norm. The full flat
constant test is preserved by the two $L^{-3/2}$ ends with
the $L^3$ child factor. Starting with the regular matching
pair, these bounds control its reading error after each step,
also after division by the unit reading multiplier. Iterating
at most $3K$ times and using the inverse bound two gives
$\|\widetilde v_t-v\|\le p_q^{C K}y_q^{-1/2}$. The same error
bounds the accumulated joint scalar comparison. Indeed one
differenced input or the replacement error occurs in each
product difference, and the initial counts $C R_t^4$ per test
fit $p_q^{C K}$.

Let $P$ be the flat projection at each level and $X_g$ its
graph over plus. For the creation at $u$ followed by removal
at $v$ the normalized overlap is $v^\dagger M u$,
$M=\binom{1}{X_g}P_+$, writing $P_+$ as coordinate extraction.
The creation at $Mu$ kills the ket, the other at $(1-M)u$
kills the bra. For the regular arguments $(1-P)u,Pv$ this
contraction becomes
\[
                  P M(1-P)=M-P .
\]
This follows from $PM=M$ and $MP=P$. Reversing the two
arguments gives the negative. Thus one subtracts $P_{-+}$ from
the graph on the regular slots. Use this contraction on every
regular word. The rectangular substitution followed by the
same bra gives the incoming value by occupied §2 and orders §1,
first on matched AP meshes then in the cover limit by the
integrable $C_j/|p|$ shell bound. At $q-K$ the remaining array
contributes at most $p_q L^{-2.9 K}+p_q^{C K}y_q^{-1/2}$
by (3) and the same site bound. This proves the evaluation
by the projected functional at $t$.

In spin coordinates the pole is $-2i\slashed p/|p|^2$.
The subtracted block is analytic. The remainder after a smooth
cutoff on the pole has derivative bounds $C_j |p|^{-m}$,
$m\le5$, by orders §1 and the quadratic zero of the principal
multiplier minus one. On shells of radius $r$ its transform
at displacement $x$ costs $C_j r^4(1+r|x|)^{-5}$ by parts.
Summation and five integrable derivatives of the omitted
homogeneous tail give $O_j(|x|^{-4})$ for $|x|\ge1$.
With $\varepsilon=1/R_t$ every cross line spans at least
$c/\varepsilon$ sites. Each stencil carries $\varepsilon$
and each propagator scales by $\varepsilon^3$. This cancels
the two volume sums. The error including mesh quadrature is
$O(p_q\varepsilon)$ uniformly under the shift.

For $x$ now a continuum separation let
$S(x)=\slashed x C^{-1}/(\pi^2|x|^4)$. Two alternating
spin forms $b,b'$ have connected contraction
$-4\sum b_{ij}b'_{kl} S_{ik}S_{jl}$ from the two pairings,
the factors $1/2$ and the eight colours. Clifford trace gives
the mass product $8/(\pi^4 |x|^6)$ and the axial components
$16(2x_\mu x_\nu-\delta_{\mu\nu}|x|^2)/(\pi^4|x|^8)$.
For $I=\int f(u)g(v)|u-v|^{-6}du\,dv>0$ the joint scalars
of (2) for the mass and axial trace therefore equal
\[
            8 I/\pi^4,\qquad -32 I/\pi^4
\]
up to $C[p_q(R_t^{-1/4}+L^{-2.9K}+R_t^{-1})+
p_q^{C K}y_q^{-1/2}]\le C S_{y_q}^{-1/2}$ since
$K(1+\log\log y_q)^3=o(\log y_q)$.

At the stop $s$ the cost of a term containing an array after
division is bounded by (3) times $e^{2C'_j y_s V_s}$, with
a further factor $1+|w_1|+|w_2|$ for a two-label product,
where $w_i$ are the already extracted single scalars.
The first cost is $\le M_{s,q}^{-1}$ since $V_s\le C_B Z_s^{16}$
and $q-s\ge y_s(\log y_s)^{18}$, $Z_s=1+\log y_s$.
The microscopic single means vanish by charge and by pair
flips with translations. Applying the bound to each single
gives $|w_i|\le M_{s,q}^{-1}$. Hence the computed values
also hold for the full divided moments. To recover a raw
orientation multiply by $R_N\Lambda_q\cdots\Lambda_{N-1}$.
This is the exact inverse of (2) for arbitrary profiles.
The two factors of $R_N$ cancel, the mass block has no mixing
and the trace denominator stays nonzero in these units.
Tangent (2) now proves (1).
