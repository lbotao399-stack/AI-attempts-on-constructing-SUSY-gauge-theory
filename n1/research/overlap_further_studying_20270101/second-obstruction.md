# The translation test for the second odd source

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical field hypotheses
of [Translation obstruction](translation-obstruction.md) through
$N=16$, including the existing finite list calculations in
[Physical §3](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
and [Localization §§1–6](../overlap_quantum_supercharge_rigidity_20261229/localization.md).
No assumption on the measured value of $\xi$ enters the rank here.

Write $U$ for the odd line at $(14,5)$ and $W$ for the even line
at $(16,4)$, of dimension eighteen. On physical graded cohomology
the map
\[
               [U]\mapsto[p_1 v_2-p_2 v_1],\qquad
                  q_{\rm gr}v_i=p_i U                              \tag{1}
\]
is an isomorphism onto $W$. In particular $U$ can be normalized
without testing its first instanton variation. We prove a general
nonvanishing statement for the constant Hamiltonian contraction
used in this argument. It also gives an independent test at $Y$.

## 1. A constant-axis and a first-derivative test

Use the given localized Cartan complex of Localization,
with even variable $\beta$ inverted and the odd Hamiltonian
jets $\gamma_A$ of positive order. Denote the list action by
$D_L$ and the contraction for the constant polynomial one
by $\iota$. For odd $m$ put
\[
        Y_m=\beta^m\gamma_{01}\gamma_{02}
                          \gamma_{10}\gamma_{11}\gamma_{20}.
\]
By the minimum-cost result of Localization §2 this represents
the odd class at $(r,j)=(5,8)$, where $j$ is the number of
derivatives. By its Proposition E, $\iota$ anticommutes with
$D_L$ and replaces one $\gamma_A$ by $\beta_A$ with the
exterior sign. We claim
\[
                       [\iota Y_m]\ne0                              \tag{2}
\]
in the localized complex. This assertion concerns the action on
the supplied classes. It requires no generic-rank specialization
in the boson exponent.

Suppose $D_L F=\iota Y_m$. Take the homogeneous component of $F$
of ghost degree three, derivative order six and even degree $m+2$.
These follow from the shifts in Localization §2. Average $F$
to a rotation scalar as the target is one. Write $V_j$ for
the space of degree-$j$ homogeneous polynomials in two variables
with its standard $\mathrm{SL}_2$ action. Regard a ghost
polynomial as an alternating form on Hamiltonians of positive
order, taken modulo constants. We will use arbitrary coefficients
of these polynomials at the origin.

At constant nonzero $\beta=\beta_0$ the right side vanishes.
There the supplied identity
\[
   D_L\gamma=\{\gamma,\gamma\}/(2\beta),\qquad
                      D_L\beta=-\{\beta,\gamma\}/\beta
\]
says that the restriction $F_0$ is closed for the ordinary
Lie algebra differential of the polynomial Poisson bracket,
up to a common nonzero factor. In particular derivatives of
the coefficient field $\beta$ make no contribution since
the variation is identically zero on the constant background.

There are just two possible restrictions of $F_0$. They have
argument orders $(2,2,2)$ and $(1,2,3)$. Indeed the partition
$(1,1,4)$ gives no scalar since $\Lambda^2 V_1$ is trivial.
The other two spaces of scalars are each one-dimensional:
$\Lambda^3 V_2$ is trivial and $V_1\otimes V_2$ contains $V_3$
once. The $(1,2,3)$ invariant on arguments $a,b,c$ is
proportional to
\[
                      \langle\{a,c\},b\rangle_2 ,
\]
where the invariant symmetric form on $V_2$ pairs $x^2,y^2$
nontrivially for coordinates $\{x,y\}=1$.

Evaluate the differential on $x,y,x^3,y^3$. Of the cross
brackets only $\{x,y^3\}=3y^2,\{y,x^3\}=-3x^2$ can enter.
They have the same exterior sign after the remaining arguments
are ordered and give equal nonzero contributions. The constant
bracket is discarded, and the bracket of the cubics would require
$(1,1,4)$. Thus the $(1,2,3)$ coefficient vanishes. Next use
$x,y^3,x^2,xy$. The only term of type $(2,2,2)$ uses $3y^2$
beside $x^2,xy$. The three quadratics are independent, so the
second coefficient vanishes. Hence $F_0=0$ at **every** nonzero
constant $\beta_0$.

Now take $\beta=\beta_0+\varepsilon\lambda$ with
$\lambda\in V_1$, keeping the first order in $\varepsilon$.
On one linear Hamiltonian $a$ and three quadratics
$B_1,B_2,B_3$, the right side at this order is a nonzero
multiple of
\[
              \beta_0^m\{\lambda,a\}\,
                         \operatorname{vol}(B_1,B_2,B_3).           \tag{3}
\]
This follows by replacing either of the two first jets of
$\gamma$ by the corresponding component of $\lambda$.

The left side has zero invariant coefficient here. To see this,
take the linear part $F_1$ in the perturbation of $\beta$. The
change of the bracket on the ghost arguments multiplies $F_0$
and so vanishes. The variation by a linear Hamiltonian changes
the linear perturbation by a constant, which contributes zero
by $F_0=0$ for every $\beta_0$. A quadratic acts on the linear
perturbation by the linear Hamiltonian action. Thus only the
restriction
\[
                  F_1(\lambda;a,B_1,B_2)
\]
is needed. It is a two-cochain of $\mathfrak s=V_2\simeq
\mathfrak{sl}_2$ with values in $(V_1\otimes V_1)^*$.
The bracket terms between a quadratic and $a$ and the
variation of $\lambda$ give the coefficient action on
these two slots. Explicitly the background variation is
$\{B,\lambda\}/\beta_0$, while the ghost variation uses
$\{B,a\}/\beta_0$ in the alternating argument sum. They
enter together with the same sign, up to the common sign
convention of the cochain differential. The brackets of
two quadratics give its ordinary bracket part. There is no
contribution from higher derivatives of $\beta$ since the
linearized background variations on these arguments have
degree at most one.

Project the coefficient space to the invariant alternating
pairing. The action terms disappear, as this projection
kills the Lie algebra action. The bracket part is now the
trivial-coefficient map $\Lambda^2\mathfrak s^*\to
\Lambda^3\mathfrak s^*$, which is zero: the source is
spin one and the target trivial. This contradicts (3),
proving (2).

## 2. Returning to the physical cut

For $m=1,3$ the representatives occur on the finite list
lines of $Y,U$ respectively. Exactness before localization
would imply exactness afterwards. To identify the map use
the same bounded three-scale inverse as in Translation
obstruction (3)–(4), on $N=14,15,16$ for $U$. There is no
survivor at $N=15$, so all intermediate inverses are taken
only on charge images. The formed matrix is a nonzero
rescaling of the fixed physical translation map. Its limit
in the list coordinates is $-[\iota Y_3]$ up to the chosen
nonzero source normalization, by exactly the commutator in
(5) there. In fact the constant and the two linear contractions
preserve the lists, and only the last projection is tested by
localization. By (2) this limit is nonzero. The receiving
line is one-dimensional by the existing physical table, so
(1) follows.

No claim on extending the physical identification to all odd
$m$ follows from (2) alone. Nor does (1) decide whether $U$
is closed under the full charge. The [finite checks](test_np_second_obstruction.py)
test the two alternating probes and the zero scalar projection
for every basis tensor.
