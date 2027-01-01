# Fixing the first secondary normalization from small Ward equations

We want to know which multiple of the explicit odd source is obtained from a homotopy for the chiral square. The problem and the pure-ghost coefficient ansatz are from [Quantum-BPS-Ring §9](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md). Here we give a small uniqueness argument. In this class the answer follows from the charge itself without importing any product kernels, homotopy coefficients, secondary cocycle, or stored primitive for $S X$.

Use the **first-partner** units of [the charge note](quantum-q.md), including the factor two in $S=2\operatorname{tr}(c_{10}c_{01})$. Write
\[
  B=\kappa^{AB} b_A b_B,\quad X=x+h m+h^2 n,\quad x=-BS/4,\quad
  d=\delta+h q_1+h^2 q_2+\cdots .
\]
Let $a$ be the scalar pure-ghost primitive $\delta a=S^2$. The three-ghost space at $(2,2)$ is one-dimensional, and [the calculation](secondary.py) constructs $a$ from the trace bracket and checks the equation. In particular $da=S^2$.

[The all-jet construction](all-jets.md) realizes the assumptions below in the formal fan model by two-chart descent.

## 1. Statement and precise assumptions

Suppose the diagonal chiral multiplication $L$ and square homotopy $H$ satisfy
\[
 [d,L]=0,\qquad \{d,H\}=L^2,\qquad
 L=M_S+h\theta+h^2 L_2+\cdots,\qquad H=M_a+h\eta+\cdots .             \tag{1}
\]
Here $M$ is ordinary multiplication. The symbols $L,H$ have bidegree $(1,1),(2,2)$ and ghost increments two and three, respectively. They are scalar. At order $j$ they remove $j$ even letters. Assume the following structural properties on the tested inputs.

* $\theta$ replaces one even jet by a pair of positive ghosts, with simultaneous colour and rotation covariance. Other slots stay fixed.
* $L_2$ removes two even letters with pure-ghost coefficients and commutes with ghost spectators. We use only $L_2(x)=-S L_2(B)/4$ and its vanishing on fewer than two even letters.
* $\eta$ acts on the undifferentiated even pair by replacing one letter by three ghosts and leaves all pure-ghost spectators fixed with the graded sign. We use only that $\eta(B)$ has an undifferentiated even spectator and $\eta(x)=-S\eta(B)/4$.

The following identity is exact under these hypotheses, either formally or at nonzero $h$ for the homogeneous maps. For a scalar primitive $dw=LX$ put $Y_{\rm sec}=HX-Lw$. Then
\[
                    \lambda(Y_{\rm sec})=h,\qquad
                   [Y_{\rm sec}]=h[P]                               \tag{2}
\]
where the cohomology assertion uses the one-dimensional source at nonzero $h$ of [physical.md §3](../overlap_quantum_supercharge_rigidity_20261229/physical.md). The scalar pairing holds with the regular primitive constructed below. At a nonzero specialization the primitive can be replaced by any other one since the difference is a cycle in the empty $(N,r)=(8,3)$ cohomology block. The same pairing follows for regular families by specialization. This does not identify the operators in (1) with a specified physical prescription.

## 2. First multiplication and two forced images

For the action of $\theta$ on $b$ or $\partial_i b$ only two coefficients are possible. Use
\[
 D^2(F,G)=\sum_{j=0}^2(-1)^j\binom2j
      (\partial_1^{2-j}\partial_2^j F)
      (\partial_1^j\partial_2^{2-j} G).
\]
With the trace form lowering the first structure-constant index, the rules are
\[
 b_A\mapsto t_0 f_{ABC}D^2(c^B,c^C),\qquad
 \partial_i b_A\mapsto t_1 f_{ABC}D^2(\partial_i c^B,c^C).
\]
Indeed the adjoint occurs once in the product of two colour triplets. For the rotation scalar of derivative degree four only the split $(2,2)$ of the two positive jets contributes. For spin $1/2$ at degree five only $(3,2)$ and its exchange contribute. The exterior sign and antisymmetry of the bracket identify the exchanges. All inputs below use even jets of order at most one where $\theta$ acts.

On $F=B,m$ the first equation of (1) gives
\[
                [\delta,\theta]F=S q_1 F-q_1(SF).
\]
The two columns for the unknowns have disjoint nonempty tests. On $B$ only the first column is nonzero, on $m$ only the second. The solution is $t_0=2/3,\ t_1=1/2$. This is checked on every coefficient of both equations with the fan normalization in the charge note.

Set $T=\theta(B),\ U=\eta(B),\ V=L_2(B)$. Since $\delta B=0$, (1) gives
\[
\begin{aligned}
 \delta U&=2S T-q_1(a B)-a\,q_1B,\\
 \delta V&=\theta(q_1 B)+S q_2B-q_1 T-q_2(S B).
\end{aligned}                                                       \tag{3}
\]
The scalar space for $U$ contains one undifferentiated even letter, three ghosts and six derivative indices. It has dimension four, with tree rank four. For $V$ the scalar pure two-ghost space of degree six has dimension one, with tree rank one. Thus (3) fixes both images. The solutions for $T,U,V$ have 9, 133 and 6 terms respectively. Without the restriction on the even spectator the first of these injectivity arguments would fail.

## 3. Why one must extend the primitive by one more order

Take $w=w_0+h w_1+h^2 w_2$ with $w_0=-Ba/4$. This solves the tree equation. The remaining two equations are
\[
 \begin{aligned}
   \delta w_1 &=S m-S T/4-q_1 w_0,\\
   q_1 w_1+\delta w_2 &= S n+\theta(m)-S V/4-q_2 w_0.                \tag{4}
 \end{aligned}
\]
No higher term can occur by the even count. At $(4,4)$ with three ghosts the scalar dimensions for $w_1,w_2$ are 11 and 3. The separate first equation has rank seven. Adding the functional $\lambda_0(S w_1)$ to its rows increases the rank to eight. Hence this quantity cannot be read from a solution of just that equation.

The joint system has rank eleven. The actual right side lies in its image and the same functional now lies in its row span. An eleven-term row gives
\[
                             \lambda_0(S w_1)=1/15.
\]
The script checks both equations on the resulting words, with 24, 326, 48 terms at successive orders for one choice of the primitive. For the dimensions it takes the two successive character differences of [upper.py](upper.py). For the fixed even slot in (3) the colour multiplicity is the weight-one minus weight-two multiplicity of the three ghosts. Spanning columns use all pairs of determinant derivatives between slots with the indicated distribution restrictions. For one even and three odd slots use a dual pairing and a trace pairing, and for three odd slots use the lowered structure constant. Exact rank against the dimensions proves spanning. The computed tree images also check the cancellation of undifferentiated ghosts.

Finally $a x-S w_0=0$ identically. The next term of $HX-Lw$ and its pairings are
\[
\begin{array}{c|rrrr}
 &a m&-S U/4&-S w_1&T a/4\\ \hline
 \lambda_0&0&16/15&-1/15&0 .
\end{array}
\]
The sum is tree closed with Cartan coefficient $-60$. At order two there is no even letter and both parts of $\lambda$ vanish. This proves (2). In particular the equality of the pairing to one after removing $h$ is independent of the choice of solution of (4).

## 4. The physical coefficient this would determine

Use the physical filtration, square homotopy and choice of $X$ in [weight-four.md §§1–2](weight-four.md). Work in the same coordinates for the fields, chiral operator, differential and square throughout. If the transported diagonal differential is $d$ and the induced diagonal maps on the reduced complex satisfy (1) with the structural properties above, the symbol of the physical secondary source is $h[P]$. In fact the top equation for its primitive is $dw=LX$, and any change of its solution contributes a diagonal boundary. The physical identity $qY_{\rm sec}=-\xi X$ therefore gives
\[
                    h k=-\xi,\qquad d_{\rm lower}[P]=k[X] .          \tag{5}
\]
If the transported diagonal is $s d$, scale the homotopy and primitive by $s$ in (1)–(4). Then the original physical source has symbol $(h/s)[P]$, and the coefficient in the original charge is $-s\xi/h$. Rescaling the chiral bilinear also rescales its square. In particular one cannot insert the hidden-product file's $C_0$ in (5) without changing the normalization.

The hypotheses concern the diagonal **operators**, including the transferred homotopy. An arbitrary conjugation of the differential does not preserve the pure-ghost coefficient condition, and a vanishing commutator on final cohomology does not imply it. Equation (5) needs no independent matching of a 597-term source once these small operator tests hold. It still needs the tests for the physical prescription, and a determination of the separated $\xi$. It gives no absolute instanton measure or common-subtraction value for $\nu_{\rm prod}-\nu_Q$ by itself.
