# The polar overlap on the entire plaquette collar

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. Setting and statement

Use the physical shifts and half-overlap of
[Overlap §1](../mass_gap_d01_localized_overlap_energy_20261229/overlap.md)
on any sufficiently large admitted torus. Allow any flat spin signs.
Use counting norms, Hermitian Euclidean Clifford matrices, periodic
fundamental $SU(2)$ links and their adjoint action on color. The
[original support](../overlap_adjoint_20261205/gauge_weight.md)
gives, for each positive plaquette $p$ counted once,
$$
 r_p=\|1-U_p\|\le1/120,\qquad E_p=1-\operatorname{Tr}(U_p)/2=r_p^2/2,
 \qquad d_p=\|1-\operatorname{Ad}U_p\|\le2r_p\le\epsilon=1/60 .
$$
Write $T_i$ for the four forward covariant shifts,
$L_i=1-(T_i+T_i^*)/2$, $L=\sum L_i$, $\delta_i=(T_i-T_i^*)/2$,
$A=\sum\gamma_i\delta_i$, $H=L-1+A$, $S=|H|$,
$D=(1+HS^{-1})/2$. For a chiral spinor $w$ set
$$
       e^2=2\langle w,Lw\rangle=\sum_i\|(T_i-1)w\|_2^2 .
$$
At each site put
$$
 B(x)=\tfrac14\sum_{p\ni x}d_p^2,\qquad
 G_{ij}(x)=\tfrac14\sum_{p\ni x,\ p\parallel ij}
                  2\sin\theta_p\,n_{p,x},\quad i<j .
$$
Here the positive loop based at $x$ by cyclic change of starting
point is $\exp(i\theta_p\, n_{p,x}\cdot\sigma)$, $\sigma$ the Pauli
matrices, $0\le\theta_p<\pi$. Interpret a zero angle by continuity.
Use $i\sigma_a/2$ as the orthonormal color basis for the Lie bracket
in the adjoint spinor action. Let $\pi_\pm$ be the two orthogonal
Hodge projections in the unordered-pair norm, labeled by the
chirality on which the corresponding Clifford action is nonzero.

**Proposition.** For either chirality $\tau$ of $w$,
$$
 .961 e^2\ \le\ 28\|Dw\|_2^2+
     \sum_x\left(\sqrt{8/3}\,|\pi_\tau G(x)|+3.65 B(x)\right)|w(x)|^2 .
                                                                    \tag{1}
$$
In particular the two chiralities use the same field $G$.
No hypothesis involves a derivative of curvature, the maximum
of the spinor, or an error tending to zero with the collar width.

## 2. A square with four equal transports

Direct multiplication using $\delta_i^2=L_i^2-2L_i$ gives
$$
 S^2=1+Q-F+C,\qquad Q=\sum_{i<j}\{L_i,L_j\},\quad
 F=\sum_{i<j}\gamma_i\gamma_j[\delta_i,\delta_j],\quad C=[L,A].
$$
All three are Hermitian. Decompose each as a sum over positive
faces. Each summand acts on the four corners alone, followed by
extension by zero. For a face in plane $ij$ order the corners
$x,x+i,x+i+j,x+j$ cyclically, numbered $a=0,1,2,3$. At $a$ let
$s,t$ be the two signs for steps along $i,j$ into this face.
In just this square choose frames making the four transports in
the cyclic direction equal to
$R=\operatorname{Ad}\exp(i\theta_p n_{p,x}\cdot\sigma/4)$.
Starting at corner zero one finds successive frames recursively.
Consistency is exactly $R^4=\operatorname{Ad}U_p$. Spin seam signs
can be removed on this square since their product is one.
Write $J=R^2-R^{-2}$, with $\|J\|=d_p=2\sin\theta_p$.
Using indices modulo four, the three summands in these frames are
$$
\begin{aligned}
 (Q_p w)_a&=\tfrac12w_a-\tfrac12(R w_{a+1}+R^{-1}w_{a-1})
                         +\tfrac14(R^2+R^{-2})w_{a+2},\\
 (F_p w)_a&=\tfrac14\gamma_i\gamma_j Jw_{a+2},\\
 (C_p w)_a&=\tfrac14(t\gamma_i-s\gamma_j)Jw_{a+2}.
\end{aligned}                                                       \tag{2}
$$
Indeed the $i,j$ path minus the $j,i$ path is $stJ$.
Its coefficients in $F,C$ are respectively $st\gamma_i\gamma_j/4$
and $(s\gamma_i-t\gamma_j)/4$. For $Q$ each corner receives the
constant $1/2$ from each of four faces in this plane, each
unoriented edge term is shared between two faces, and each
two-step path occurs once. These computations remain valid when
the face frames of neighboring terms differ.

## 3. Negative part and the change to a site field

Let $P=\sum_p (Q_p)_-$, using the positive magnitude of the negative
part **on each face**. Thus $Q\ge-P$. Put
$e_p^2=\sum_a|Rw_{a+1}-w_a|^2$. Each positive edge belongs to six
faces, so $\sum_p e_p^2=6e^2$. In color eigenphase
$z=0,\pm\theta_p/2$ of $R$ and angular mode $k=0,1,2,3$ around the
square, write $c=\cos(k\pi/2+z)$. The eigenvalues of $Q_p$ and the
edge form are respectively $c^2-c$ and $2(1-c)$.

Put $b=\sin(\theta_p/2)\le1/240$, $l=\cos(\theta_p/2)\ge.9999$,
so $d_p=4bl$.

* At $k=0$ the loss $c(1-c)$ is at most
  $b^2/(1+l)\le .0315\,d_p^2$. At $k=2$ there is no loss.
* At $k=1,3$ the ratio of the loss to the edge eigenvalue is
  $\max(c,0)/2\le b/2\le.0021$.
* The loss itself is at most $1/240$ in every case.
  There are 24 face incidences per site.

With $B_w=\langle w,Bw\rangle$, this gives
$$
          \|P\|\le.1,\qquad
          \langle w,Pw\rangle\le.0126e^2+.126B_w .                  \tag{3}
$$

Replace the opposite corner in $F_p$ by the same corner to obtain
$\bar F_p$. In (2), $\gamma_i\gamma_jJ$ is Hermitian, so
$$
 \langle w,(F_p-\bar F_p)w\rangle
    =-\tfrac18\sum_a
       \langle w_a-w_{a+2},\gamma_i\gamma_jJ(w_a-w_{a+2})\rangle .
$$
Only the two odd angular modes enter. The absolute coefficient
on them is bounded by $d_p/2$ and the edge coefficient is at least
$2(1-b)$. Since $6\epsilon/(4(1-1/240))<.0252$, we have
$$
 |\langle w,(F-\bar F)w\rangle|\le.0252 e^2,\qquad
 \bar F(x)=\sum_{i<j}\gamma_i\gamma_j\operatorname{ad}(G_{ij}(x)).
                                                                    \tag{4}
$$
For the last identity use the exact sine in $J$, then return to
the site frame. Each change to another corner along the square
conjugates the based loop and its axis together.

## 4. A joint estimate at a site

The square-root loss is important here. Adding the squared norms
of two separate row estimates would waste part of the action.

At a fixed site take the 24 inputs $b_{ijst}$ to be $Jw_{a+2}$
returned to the original site frame, indexed by plane and quadrant.
Use the direct-sum norm with weight $1/4$ per input, so
$$
    \sum_x\tfrac14\sum_{ijst}|b_{ijst}|^2\le B_w .
$$
This follows by the opposite-corner permutation on each face.
Let $M,N$ be the row maps with coefficients $\gamma_i\gamma_j$
and $t\gamma_i-s\gamma_j$, respectively, summed with weight $1/4$.
Their outputs are $Fw,Cw$. By the Clifford relations and the four
sign sums,
$$
             MM^*=6,\qquad NN^*=12,\qquad MN^*=0 .
$$
Thus the stacked map with rows $\sqrt2 M,N$ has squared norm $12$.
The single row $M-N$ has squared norm $18$, for arbitrary inputs,
including ones of mixed chirality. Consequently
$$
       2\|Fw\|^2+\|Cw\|^2\le12 B_w,\qquad
       \|(F-C)w\|^2\le18 B_w .                                      \tag{5}
$$
In this section unmarked norms are two-norms.

Set $X=P+F-C$. Since $B\le6\epsilon^2$, (3) and (5) give
$\|X\|\le.1+\sqrt{108}\epsilon<.274$.
For chiral $w$, $P$ and $F$ preserve chirality, $C$ reverses it.
In particular
$$
 \|Xw\|^2\le 2\|Pw\|^2+2\|Fw\|^2+\|Cw\|^2
        \le .2\langle w,Pw\rangle + 12 B_w .                        \tag{6}
$$
Operator monotonicity gives $S\ge\sqrt{1-X}$ because
$S^2\ge 1-X>0$. By the scalar identity on the spectrum of $X$,
$$
  2(1-S)\le X+\frac{X^2}{(1+\sqrt{1-X})^2}
              \le X+.293X^2 .
$$
The denominator is at least $1.85^2$. We use no commutation
between $S$ and $X$.

## 5. Return to the chiral physical operator

Let $\Gamma$ denote chirality. The polar identity in
[Plaquettes (3)](../overlap_adjoint_20261205/plaquette_low_mode_count.md)
gives
$$
 4DSD^*=S+\Gamma S\Gamma+2(L-1),\quad \|S\|\le7,\qquad
 e^2\le28\|Dw\|^2+2\langle w,(1-S)w\rangle .
$$
Indeed $D$ is normal and $\Gamma w=\pm w$. Apply (3)–(6) and
$\langle w,Cw\rangle=0$. The losses on top of
$28\|Dw\|^2+\langle w,\bar F w\rangle$ are bounded by
$$
    \big(.0252+1.0586\cdot.0126\big)e^2
             +\big(1.0586\cdot.126+12\cdot.293\big)B_w
       \le .039e^2+3.65B_w .
$$

For clarity we derive the spin constant used to finish (1).
This is the sharpening in
[Claude Opus 5.6, #1602 §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/80c63694f8ebff5f2820b7a5dd9707bb9e6e2b62/n1/research/mass_gap_d01_conformal_mode_threshold_20261229/threshold.md)
of [Threshold §2](../mass_gap_d01_localized_overlap_energy_20261229/threshold.md).
The three active pairs of complementary planes have equal or
opposite Clifford products on a Weyl space. Taking the sums or
differences of coefficients produces a real $3\times3$ matrix
of Frobenius norm $\sqrt2|\pi_\tau G|$. The spin-color action
contracts it, up to signs and axes, with $\sigma_j\otimes J_a$,
where $J_a$ are the spin-one matrices $-i\varepsilon_{abc}$ on
color indices $b,c$. For a unit vector $\psi$ let $\rho$ be its
color density and let $M_{ja}$ be these nine expectations.
In fact
$$
 \sum M_{ja}^2=2-\operatorname{Tr}\rho^2-
                 \operatorname{Tr}(\rho\bar\rho)
              =2-2\|\operatorname{Re}\rho\|_F^2\le4/3 .
$$
To see this, on two copies $\sum_j\sigma_j\otimes\sigma_j$ is twice
the spin swap minus identity and $\sum_a J_a\otimes J_a$ is the
color swap minus $|\Omega\rangle\langle\Omega|$ with
$\Omega=\sum_b e_b\otimes e_b$. On $\psi\otimes\psi$ the spin swap
can be replaced by the color swap. The latter fixes $\Omega$, has
expectation $\operatorname{Tr}\rho^2$, and the rank-one term has
expectation $\operatorname{Tr}(\rho\bar\rho)$. Finally the real part
of the density has trace one. Cauchy gives (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
