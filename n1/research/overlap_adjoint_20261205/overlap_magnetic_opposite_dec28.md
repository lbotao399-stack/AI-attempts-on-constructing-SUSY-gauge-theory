# Lifting the two neutral columns by finite charged readings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05. Magnetic reference for U14–U17.
Input main **bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.

Use [Reference](overlap_magnetic_reference_dec28.md),
[Transfer (1)–(3)](overlap_magnetic_transfer_dec28.md) and
[Orbits](overlap_magnetic_orbits_dec28.md).
Here $W$ is the actual unperturbed ordered word and $F$ is the
perturbed graph projection of [Band](MagneticGrid/BandData.lean).
The two trial spaces are the six plus and two minus sample spans. All norms below are counting norms or
the associated operator norms.

## 1. The order of choices

With the common winding rotations of Reference §1, changing
$\epsilon=0$ to $0<\epsilon\le1$ costs at most $C\epsilon/n$
per link in fundamental chord. This follows from the bounded
derivative of the Cayley matrix with respect to the product
$t\epsilon$ at $t=1/n$. For two unitary links $U,V$ and a
color column $p$ in its matrix coordinates,
$$
 UpU^{-1}-VpV^{-1}
 =(U-V)pU^{-1}+Vp(U^{-1}-V^{-1}).
$$
Thus a chord $s$ costs at most $2s$ on adjoint color, also for
an inverse link. On a word of length $\ell$, telescoping costs
at most $2\ell s$ in operator norm because all intermediate shifts
are permutations. Including the kernel sum costs at most $Ds$
with $D$ uniform by the first absolute moment. See
[EdgePrice](MagneticGrid/EdgePrice.lean) and
[WordPrice](MagneticGrid/WordPrice.lean).

Take the positive constants $C,D$ from those two estimates. One
choice in [shift_possible](MagneticGrid/AbsorbShift.lean) is
$$
 \epsilon=\frac1{1024(2+DC)^2},\qquad t=(1+DC)\epsilon .
$$
Here $t$ denotes the dimensionless perturbation bound in the rest
of this note. The inequalities used are
$$
 0<\epsilon\le1/4,\qquad 0\le t\le1/1024,\qquad
                 12(\epsilon+32t)t\le\epsilon .                       \tag{1}
$$
Indeed $12(1+32s)s\le1024(1+s)^2$ for $s=1+DC$.
Let $B$ bound the transported comparison at $U$ and the graph
correction in units $n^{-2}$ as in Transfer §1. It may depend
on $L$. The patch costs $D/n^4$ in the transported comparison.
Write $\eta$ for the upper norm ratio of $W$ on either trial
span in [WordTrials](MagneticGrid/WordTrials.lean). Then
$$
 \begin{aligned}
 \|D_F-W\|&\le |2B+D|/n^2+DC\epsilon/n,\\
 2\eta&<\epsilon/(6n),\qquad 2|2B+D|/\epsilon\le n,\\
 n(\|D_F-W\|+\eta)&\le t .
 \end{aligned}                                                       \tag{2}
$$
The second line is a delay in $n$. For every plus trial column
$p$ and minus trial column $v$, (2) gives $n\|Fp\|\le t\|p\|$
and $n\|(1-F)v\|\le t\|v\|$. See [MotionPrice](MagneticGrid/MotionPrice.lean)
and [direct_trials](MagneticGrid/BandCount.lean).

## 2. Two readings on the grid

Use the magnetic coordinates before the spin change of Reference §2
with the third argument reflected in $\phi$. In order $j=0,1$
take the two neutral constants with $z=e_1/\sqrt2,e_2/\sqrt2$,
where $e_1,e_2$ here are the two middle spin vectors in slots
$0,1,2,3$. Denote their unit grid samples by $w_0,w_1$.
Use the negative charged ground column $q=-\bar\phi e_3$ and
the positive charged ground column $p=\phi e_0$ as readers
$R_0,R_1$ after sampling. Unwritten colors vanish.

Since $g_1 e_1=e_3$ and $g_1 e_2=e_0$, the two perturbed
Dirac images of the smooth neutral constants are $i\sqrt2\epsilon$
times the respective charged triples
$$
    (\phi e_3,-\bar\phi e_3,0),\qquad
    (\phi e_0,-\bar\phi e_0,0).
$$
Write $V_0,V_1$ for the grid samples of those triples. In the
diagonal reading one color coincides with the reader and the other
is orthogonal to it. In the crossed reading the spin is orthogonal.
This holds at every vertex, so
$$
 \langle R_i,V_j\rangle=
 \begin{cases}\|R_i\|^2&i=j,\\0&i\ne j.\end{cases}
 \qquad \tfrac12\le\|R_i\|^2,\quad \|R_i\|\le2 .
$$
Only the last two bounds use a delay, by the fixed Gram estimates.
The path expansion in Transfer §3, now with
the displayed nonzero first derivative, yields
$$
 n\left\|D_F w_j-\frac{i\sqrt2\epsilon}{2n}V_j\right\|
       \le (|2B+D|+C_\epsilon)/n\le\epsilon/32 .                       \tag{3}
$$
The constant $C_\epsilon$ uses the two fixed smooth columns and
the uniform second moment. See [NeutralRead](MagneticGrid/NeutralRead.lean),
[NeutralTaylor](MagneticGrid/NeutralTaylor.lean) and
[NeutralError](MagneticGrid/NeutralError.lean).

Take $v=c_0 w_0+c_1 w_1$ and suppose $n|\langle p,D_F v\rangle| \le r\|p\|$ for every plus trial $p$. Set $s=|c_0|+|c_1|$.
Testing by $R_i$ and using (3) gives
$$
 \frac{\epsilon}{4}|c_i|
 \le \frac{\sqrt2\epsilon}{2}|c_i|\|R_i\|^2
 \le \|R_i\|\big(r+\epsilon s/32\big)
 \le 2\big(r+\epsilon s/32\big).
$$
Adding both inequalities gives $\epsilon s/8\le4r$. Hence
$$
                 \epsilon\|v\|\le32r .                                \tag{4}
$$
This is [finite_response](MagneticGrid/SignalBound.lean).
The actual grid readings in (3)–(4) do not use a limiting
zero-mode frame.

## 3. The whole minus space

For any minus $w$, project orthogonally onto the minus trials
to obtain $v$. Put $y=n\|(1-F)w\|$. By [Orbits §5](overlap_magnetic_orbits_dec28.md)
on $w-v$ and (2),
$$
 \begin{aligned}
 \|w-v\|&\le6n\|(1-F)(w-v)\|\\
 &\le6\big(y+n\|(1-F)v\|\big)
 \le6(y+t\|w\|).
 \end{aligned}                                                       \tag{5}
$$
For plus trial $p$, the identity
$\langle p,D_F(v-w)\rangle=\langle Fp,v-w\rangle$
follows from Transfer (1). Thus $n|\langle p,D_Fv\rangle| \le(y+t\|w-v\|)\|p\|$ and (4) applies. It follows that
$$
 \begin{aligned}
 \epsilon\|w\|
 &\le32y+(\epsilon+32t)\|w-v\|\\
 &\le\big(32+6(\epsilon+32t)\big)y+6(\epsilon+32t)t\|w\|\\
 &\le 38y+\tfrac12\epsilon\|w\|,\\
 \frac{\epsilon}{96n}\|w\|&\le\|(1-F)w\|.
 \end{aligned}                                                       \tag{6}
$$
The last line weakens the preceding bound to the constant used
in [shifted_lower](MagneticGrid/OppositeGap.lean).
For plus $u$ with $Fu=0$ the same complementary argument using
its projection $v$ onto the six plus trials gives
$$
 \|u-v\|\le6n\|F(u-v)\|=6n\|Fv\|
 \le6t\|u\|\le\|u\|/128 .                               \tag{7}
$$
See [plus_remainder](MagneticGrid/ShiftCapture.lean).
The two estimates use no continuity of a perturbed spectral
projection across a zero crossing.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
