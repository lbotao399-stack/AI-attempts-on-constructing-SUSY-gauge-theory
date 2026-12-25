# Uniform summation of mixed elementary words against the retained vector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [conditional (1)–(3)](overlap_division_conditional_dec25.md)
through **16d48a1507af95d497c7dd57d012f876631264a5**,
[profiles (1)–(11)](overlap_division_profiles_dec24.md),
blob **4944a3e51a6941f607060b420a0d189d982d270e**
and [joint (1)–(7)](overlap_division_joint_dec24.md),
blob **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.

## 1. Two lengths on the original history

Take
$$
       t(N)=\lfloor(\log_L N)/8\rfloor,\quad
       0\le s\le t(N),\qquad a=a_N,\qquad d=3^i .                    \tag{1}
$$
Use the original equal sides, $\varepsilon=10^{-9}$
and the fitted massless parameters of profiles.
The cutoff onsets there may be increased to have
$t(N)\le N/4$ and, with $t=t(N)$,
$$
        e^{C_*(1+x_t+w_0)V_t}(1+d)^{10}
                  (1+x_N)^{10} L^{10t}\le a^{-\varepsilon}.         \tag{2}
$$
Here $C_*$ can be any fixed constant required
in the proof, and one may impose (2) for a
countable increasing list of such constants
by a diagonal choice. Indeed $V_t\le V_0 N^{1/2}$
and $x_t\le x+C_L\log N$. At each period
the logarithm of the left side divided by
$N$ tends to zero. The onset condition only
concerns the comparison: the microscopic
action still uses the original coupling fit
at **every** step. In particular $a_t$ tends
to zero. The auxiliary observing resolution
is independent of the observed ternary
widths $h$ in profiles (2).

Take $m$ ordinary tags of profiles (2), with
their factors $a^{1/2}$, including any count
of different widths and paths on a tag. Their
centered coefficient on the retained ket is
$T_{I,s}$ of [retained §1](overlap_division_retained_dec24.md).
We claim, before testing any gauge arguments
or the output slots, that for $m\ge1$
$$
 \boxed{\displaystyle
   \frac1{\mathcal Z}\int \|T_{I,s}\|\,d\mu
     \le \big[C a^\varepsilon (1+m)^{9/10}\big]^m .}                \tag{3}
$$
The case $m=0$ has the bound $K_s'$ of
retained (4) and is handled separately.
In (3) one may also multiply the integrand
by $e^{C'(1+x_s+w_0)V_s}$ with fixed $C'$,
by including it from the outset in (2).

## 2. Small and large degrees

First use the fixed output row $\xi$ of
retained §1. It is invariant under gauge
rotations at the output sites. Indeed for
each site and chirality its complete-line
sum is the expansion of the exponential
of the signed spin pair summed over colors,
in the ordered coefficient basis. A color
rotation preserves that sum by orthogonality.
The same is true of a spin seam sign applied
to both slots. Under fine gauge rotations
the root transformation induces the coarse
one, by the conditional laws, the raw-tree
prescription and the transformation of the
repair frames. At a fixed sequence of
gauge transformations one can therefore
change variables on the entire history at
once. In $\langle\xi,T_{I,s}\rangle$ the
only remaining rotations are those on
the data at the elementary roots. Thus
the unmatched-root argument of profiles
§2 still applies, also at roots of
intermediate auxiliary cells.

For $1\le m\le a^{-1/10^6}$ use that proof
for the signed integral of this pairing.
The single-use case is conditional (3) with
$\Lambda$ the complete-line evaluation
divided by its norm. It increases the
constant in $K_s'$ by a fixed amount.
In the case with no qualifying passage,
use retained (5) and $|\langle\xi,T\rangle|
\le 2^{3V_s}\|T\|$. The only change in the
site summation in profiles (6)–(8) is the
cap $L^{N-s}$ on $d_j$. In the bound for
a single edge choice with no other vertex
use
$$
       L^{-(N-s)p}\le(n_0 d L^s)^p h_j^{-p},
                \qquad p=3/2-\varepsilon .
$$
Raise this inequality also to the Hölder
power $6/5$ in profiles (7). All the
nonconstant edge integrals, path separation
events and cycle estimates there are
unchanged. In particular at least half the
tested long vertices have a surviving
restriction after deleting one edge per
cycle, giving the same $9/960$ power. The
site factor $a^{1/2}h_j^{2-p}$ has the
same bound at all widths. Consequently
the estimate before absorbing the losses is
$$
        e^{C(1+x_s+w_0)V_s}
        \big[C(1+m)^4(1+x_N)^6(1+d)^4
                          L^{ps} a^{9/960-\varepsilon}\big]^m .
$$
This gives $(C a^{1/500})^m$ by (2). Apply
this estimate to the paired lists in
retained (2), whose integrals are exactly
the indicated linear evaluations. For
$m\le a^{-1/10^6}/2$, every nonempty list
of $2|A|$ slots qualifies. When one list
is empty use $K_s'$ there. Thus the
bound for the integral of the norm is at
most $K_s'(C a^{1/500})^m$ before absorbing
the last volume price. All constants for
choosing chiralities and assignments are
included. This gives (3) for these $m$.

For larger $m$ use retained (5) and the
unrestricted counting argument of profiles
(10)–(11) directly with the Hilbert norm.
The terminal-vertex cost there gains at
most $L^{ps}$ per vertex from the changed
cap. The one-site bound, the cycle estimate
and $H=n/\sqrt m$ give
$$
       e^{C(1+x_s+w_0)V_s}
       \big[C(1+d)^4(1+x_N)^6 L^{ps}
                 (1+m)^{13/100+p/2}a^{-\varepsilon}\big]^m
       \le [C(1+m)^{88/100} a^{-2\varepsilon}]^m .
$$
Use $(1+m)^{2/100}\ge
2^{-2/100}a^{-2/10^8}$ as in profiles §4.
This supplies (3) on the remaining degrees.
The estimates in both cases allow the extra
multiplier stated after (3), using the
increased $C_*$ in (2) for the combined
exponential **before** applying (2).

## 3. The joint noise and equation polynomial

Keep the full lists, $M,N,Z_{\rm c},V$ and
the contacts of joint (1)–(2). In this formula
only, $N$ in $Z_{\rm c}$ denotes the skew
birth matrix, and $V$ the ordinary row matrix.
Let $\mathcal Y_s$ be the ket-valued polynomial
whose $\Phi$ on output variables $\zeta$, ordered
after the elementary ones, is
$$
      Z_{\rm c}\exp(a\eta^T V C^{-1}V^T\eta/2)
                    \Phi(\Psi;a^{1/2}V^T\eta+B_s^T\zeta).           \tag{4}
$$
Thus all contacts involving the centered
output slots have been removed. To obtain
(4) from the microscopic polynomial include
both the equation subtraction of joint and
the inverse of the elementary-output and
output-output contact factors of
[insertions (2)](overlap_division_insertions_dec24.md),
with the actual $B_s$ at the current links.
This is an exact centered product prescription.
In particular a bare equation contact incident
on one of these slots is $F C^{-1} B_s^T$,
with $F$ the equation row matrix of joint.
The contact between original elementary
sources is untouched. At empty output (4)
is exactly the original joint $Z$.

Use $\|\cdot\|_r$ for the sum over elementary
label sets of the Hilbert norm per coefficient
times the corresponding radii, with total
radius at most $R$ in each kind. We obtain
$$
 \boxed{\displaystyle
 \frac{e^{C'(1+x_s+w_0)V_s}}{\mathcal Z}
     \int\|\mathcal Y_s-Z_{\rm c}v_s^{\rm hist}\|_r\,d\mu
                         \le C_R a^\varepsilon .}                  \tag{5}
$$
Here $C'$ is any prescribed fixed constant
included in (2). The gain is for one
ordinary centered slot, since the output
can contain the other odd slot.

For the proof the argument in joint §2
applies to a Hilbert-valued polynomial.
After rotating all the gauge variables,
undo the unitary action on the output
before using the bound. The resulting
ket on $m$ ordinary tags is a polynomial
of degree at most $m$ in the entries of
the root rotations, as in §2 above.
Its $L^2$ norm in these rotations is at
most $C^m$ times its $L^1$ norm. Indeed
apply (5) of joint in each orthonormal
coordinate, take the square sum and use
the triangle inequality for the Euclidean
norm of the integrals of the moduli.
The other factors in (4) have exactly
the bounds of joint (6). Cauchy–Schwarz
in the rotations followed by (3) bounds
one term on $m+l$ labels, $m>0$, including
the multiplier in (5), by
$$
      (C\sqrt{1+l})^l
             [C a^\varepsilon(1+m)^{9/10}]^m .
$$
For $m=0$ the rotation norm of the ket
is constant on the orbit. The fine-contact
difference in joint (6) costs $a$, so
use retained (4) and (2) here. The bound
is $a^{1-\varepsilon}(C\sqrt{1+l})^l$.
Sum over sublists as in joint §3. Explicitly
one may take
$$
 C_R=\sum_{\substack{b\ge1\\\mathrm{elementary\ degrees}}}
        \frac{(2R)^b}{b!}\,[C(1+b)^{9/10}]^b <\infty .
$$
The part with $b\ge h$ is bounded using
$2^{-h} C_{2R}$. This proves (5), also
for countably many tags of finite total
radius. Every bound in (5) is in full
gauge variation and survives restriction
to any of the observed gauge algebras.
In particular no holomorphic extension
of an arbitrary bounded spectator is used.

For a polynomial of linear observations
on the retained ket with sum of operator
norms times its own radii at most the
multiplier of (5), one may now take all
these observations, even if chosen after
the complete history, and retain the same
bound for the error. Order the sources
in the resulting products by the actual
permutation. At $m=0$ the remaining leading
term is an observation of $v_s^{\rm hist}$
times $Z_{\rm c}$ at the same links. Its
bound or factorization still requires a
separate calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
