# Simultaneous small-field tests in the lifted law through zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the first step (1)](overlap_hard_correlations_target_dec24.md)
at **16e9c700cf0d48f2804d9423957c69753faf1077**.
All constants below are uniform for $0\le m\le1$.

## 1. A moving threshold

For an elementary positive plaquette $f$ put
$E_f=1-\operatorname{Tr}(U_f)/2$, $s_f=s_*-E_f$,
$s_*=1-\cos(4\arcsin(1/480))$.
Write $C_{\partial}$ for the constant in
[shell §3](overlap_shell_filling_dec23.md) after rounding to
integer radii, so its incident cost is at most
$2C_{\partial}[E(2u)-E(u)]$ with the cube deficit sums there.
Choose
$$
 0<\eta<\min\left\{\tfrac14,\tfrac14\log_2(1+1/(4C_{\partial}))\right\},
 \qquad R=2^{\lceil (\log_2\beta)/20\rceil},\qquad
 \tau=R^{-\eta/2},\qquad \kappa=\eta/80 .
$$
Thus $\sqrt\tau\le\beta^{-\kappa}$ and $R(1+\log R)^5=o(N)$.
We prove for any set $F$ of distinct elementary faces,
with $c>0$ fixed and all sufficiently large $\beta$,
$$
    \boxed{\displaystyle E\prod_{f\in F\ {\rm faces}}
             \left(\mathbf1_{\{E_f\ge\tau\}} e^{c/s_f}\right)
                   \le e^{-\beta^{2/3}|F|}.}                        \tag{1}
$$
Here and below all integrals of inverse margins use the
positive support. All gauge links, including those determining
the coarse field, are integrated in this estimate.

To track the constants in
[geometric replacement (1)–(5)](overlap_energy_replacement_dec23.md),
blob **98ad9a0f08de3e0c256da9f6afe217a38c514740**,
use precisely this $R,\eta$ and the face at which $E_f\ge\tau$.
In the small-energy case of shell §3 failure of all candidate
cubes would require
$$
 E(R)\ge \tau(1+1/(4C_{\partial}))^{\lfloor(\log_2R)/2\rfloor}
                >9^4 R^\eta .
$$
The last strict inequality holds eventually by the choice
of $\eta$. The boundary test there still costs
$9^4 R^{\eta-1/2}$. The mask uses at most $C R^4$ links
and has incident energy at least $\tau$. In the other case
[the simultaneous torus gauges (5)](overlap_cover_gauges_dec23.md)
have constants independent of $R$. With $P=\lceil(1+\log R)^5\rceil$
and $H$ seed tiles, the mask has at most
$C H (2P+1)^4 R^4$ links and incident energy at least $H R^\eta$.
The flag chain test uses $(1+\log R)^2(1+R^\eta)=o(R)$
and the end of (5) uses $(1+\log R)^2(2P+1)^4=o(R^\eta)$.
These prove the same energy halving and outgoing cap $s_*/4$
in both cases. The lists of size $k\ge1$ at the face and
the selected incoming deficit on the union $I(M)$ of incident
faces therefore obey
$$
 \log(1+\#\{M:|M|=k\})\le C k (2P+1)^4 R^4,\qquad
              E_M(U)\ge c_0 k R^{-4-\eta/2}.                       \tag{2}
$$
Indeed the seed count in geometric replacement §5 uses $H\le k$,
and there are at most $R$ shell choices. No covering number
depending on the ambient torus is included.

## 2. Price of a resampling

If two admitted fields differ on $k$ links then
$$
               |\log T_3(U)-\log T_3(Y)|\le C k.                   \tag{3}
$$
The Wilson kernel difference has rank at most $24k$ and
bounded norm. Use its resolvent identity on fixed contours
around the two gapped spectral bands to get
$\|D_m(U)-D_m(Y)\|_1\le C k$ in trace norm. In $Q$ a changed
link affects rows of at most a bounded number of cells, each
with twelve output slots, and $\|Q\|=1$. Thus the same estimate
holds for $L_m$. Apply
$|\det(1+B)|\le\exp(\|B\|_1)$ with the inverse at either
endpoint of norm at most 156 and take the square root.
There is no path between components in this calculation.

About the outgoing halved field take independent Haar balls
of angular radius $c_1 R^{-4-\eta/2}$ on the $k$ resampled
links. For $c_1$ sufficiently small the at most $6k$ incident
deficits, with bounded first derivatives, still have total
at most $5E_M(U)/8$ and each is at most $s_*/2$. The negative
log Haar volume is at most $C k(1+\log R)$ by the three-sphere
volume formula. Set
$$
 S_M=\beta E_M+\sum_{\substack{f\in I(M)\\\mathrm{faces}}}
                          \log(w(1)/w(U_f)),\qquad
 J_M=\int T_3 e^{-S_M}\,dU_M ,
$$
with $w$ the original convolution and $dU_M$ probability Haar.
The log collar term costs at least $c/s_f-C$ and is bounded
on the outgoing balls by [the angular formula (1)](overlap_collar_rotations_dec20.md).
By (3) and integration on those balls, for any $G\subset I(M)$,
$$
 T_3(U)e^{-S_M(U)}\prod_{f\in G\ {\rm faces}} e^{c/s_f}
  \le J_M\exp[-3\beta E_M(U)/8+C k(1+\log R)]
  \le J_M e^{-k\beta^{3/4}} .                                       \tag{4}
$$
Indeed $1-(4+\eta/2)/20>3/4$.
Choose a face of $F$ and sum over the list for it with
$G=F\cap I(M)$. Drop the corresponding indicators and
integrate (4). As in
[inverse margin §3](overlap_exponential_collar_dec23.md),
blob **b2992d3ce5f874933a5f6688bbd3dae6b4e2951b**,
$J_M$ restores exactly the same density, and the remaining
tests are unchanged on the exterior of $M$. The induction
on $|F|$ closes since
$$
 \sum_{k\ge1\ {\rm mask\ sizes}}
  \exp\{k[C(2P+1)^4R^4-\beta^{3/4}+6\beta^{2/3}]\}\le1 .
$$
This proves (1), also when $m=0$. The argument would fail
at (3) for the unlifted massless law.

## 3. Tree variables

In the original tree frames the tree links are one and the
solved links are the prescribed coarse links. The other
240 links per cell will be called hard. For every link $e$
in direction $\mu$ from $3X+r$, put $R_e=1$ for $r_\mu<2$
and $R_e=C(X,\mu)$ otherwise, as in
[whole coarse Haar (2)–(3)](../joint65_20261211/whole_coarse_haar_covariance_20261212.md).
Here $R_e$ with a link index denotes the reference transport.
For hard links take $X_e=\log(U_e R_e^{-1})$ in the unit
three-sphere metric. Set $X_e=0$ on fixed links. Each
difference word uses at most 18 elementary plaquettes and
each coarse face uses nine. A chord of a product is bounded
by the sum of the chords. In particular the logarithms are
single valued throughout the original support, since
$18/120<1$. The Haar density in these coordinates is
a fixed constant times $(\sin|X_e|/|X_e|)^2$.

Mark a cell when any hard link starting there has
$|X_e|>\beta^{-\kappa/2}$ or any coarse face based
there has chord greater than $\beta^{-\kappa/2}$. Each
mark requires an elementary witness of deficit at least
$\tau$ in a bounded neighborhood for large $\beta$.
For every specified set $S$ of cells we obtain
$$
 \boxed{\displaystyle
 \Pr(\text{all of }S\text{ marked})\le e^{-c_2\beta^{2/3}|S|}.}      \tag{5}
$$
Greedily choose disjoint witness neighborhoods, retaining
a fixed positive fraction of $S$. Use (1) and a bounded
number of choices in each neighborhood. For two independent
histories conditional on the same coarse links, followed by
the original coarse marginal, (5) still holds with a smaller
$c_2$ for the **union** of the marks. Sum over the $2^{|S|}$
assignments and use Cauchy–Schwarz on the joint probability.
Each history has the original lifted marginal. Independence
at distinct cells has not been assumed.

On the event of a mark in any fixed bounded neighborhood,
every fixed power of any inverse face margin there has
expectation at most $C e^{-c_3\beta^{2/3}}$. Indeed (1)
bounds its doubled moment globally and (5) gives the
remaining factor. The same reasoning applies to any
fixed product of such powers. Finally, (10) of whole coarse
Haar and translation by whole cells give, for every
individual link and elementary or coarse face,
$$
 E|X_e|^2+E\|1-U_f\|^2+E\|1-C_p\|^2\le C/\beta .                   \tag{6}
$$
Use the fixed lengths of the difference words, the
$486$ face types per cell, and $\log\beta\le V_c$ eventually.
In (6) $C_p$ is the coarse face product.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
