# Uniform conditioning of the two same-Weyl orientations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [the integer estimate](overlap_charged_charge_dec25.md)
through **3cba6e5f63d1c5193862a8817d818cb8d4a730ca**
and [inverse (1)–(7)](overlap_division_inverse_dec24.md),
blob **f12ef0115a40495304f9fa842698258455c299b8**.
All maps are at the unmarked fitted parameters. Nothing
is refitted in a marked direction.

## 1. Exchange at one fixed thermal character

Restrict the $w=3$ matrices $M_s,C_{t,s}$ to the
two-dimensional space of charge two modulo four.
The other four orientations have charge zero modulo
four. This is an exact block decomposition. Use the
two unit coordinate vectors of the ordered plus pair
and ordered minus pair, respectively. Multiplying
the second by minus one, as in [square (1)](overlap_division_square_dec24.md),
does not change any of the norm statements below.

Reflect one spatial axis about a root. In the
parent assignment use the centered cells of odd
side $L$. They are permuted by the reflection.
This choice obeys the cell bounds of
[tests §1](overlap_division_tests_dec24.md) and
all parent distances of [linear §3](overlap_division_linear_dec24.md).
Use the tensor prescriptions of
[lifts §§1–2](overlap_occupied_lifts_dec24.md),
blob **fe1f110e8e3131c4253062172201c54d73afc2d4**.
For the auxiliary placement of a linear term use
the two reflected choices with equal weight if
a choice is asymmetric. Average the whole identity,
including its mask compensation. Explicitly if $T$
is a placement of the linear step and $R_f,R_c$
are the induced reflection maps on the fine and
coarse arrays, use
$$
                 \tfrac12(T+R_c^{-1}T R_f).
$$
The square of the spin action is scalar on individual
slots and trivial on the even paired tensors with
the root frames transported. The maps on both
sides of the average represent the same insertion
after integration by [stationary §2](overlap_occupied_stationary_dec24.md)
and lifts §1. The average is complex linear. A
change of chart, path or split in the expansion
acts on the inserted tensor and on its assigned
support at once. The unmarked arrays already have
this covariance. The choices can equally be made
on individual kernel and placement identities
before marking as in lifts §2, keeping the terms
of higher order on the same choices. All norm
bounds use the arithmetic mean of the corresponding
absolute bounds. The parent map and the daughter
sum themselves need no averaging.

By [rotation §1](overlap_occupied_rotation_dec24.md),
blob **9b74dea22bc3b6cf0aa8807c834afbf127780494**,
the antiunitary reflection interchanges plus
creation and minus removal. Each change on a
single Weyl space is unitary after conjugation
of the coefficients. The induced change on its
ordered exterior pair has modulus one by the
two-dimensional determinant. The color contraction
and $h^{-2}$ are unchanged. This is the same
exchange on the flat reading $P_3$, since the two
zero-momentum ranges are precisely the two Weyl
spaces there with the same spin rotation as on the
raw columns. Thus in these coordinates the induced
antilinear map $R$ exchanges the two lines and
acts isometrically, independently of scale. Signs
of local spin trivializations square to one on
the paired test. No permutation of the thermal
axis is involved.

The bare columns intertwine $R$ with reflection
of arrays. If the finer columns intertwine, so
does $B_s^o$ by inverse (1), including the
permutation of children. Applying $P_3$ gives
$M_s R=R M_s$ at a reflected root, and the
matrix is the same at every root. Multiplying
by $M_s^{-1}$ proves the induction for $U_s^o$.
In particular
$$
                      |(M_s)_{++}|=|(M_s)_{--}| .                  \tag{1}
$$
This calculation uses the actual transferred
columns. The statement that two bare stencils
are interchanged would not on its own give (1).

## 2. Off-diagonal price on normalized columns

For $U_s^o$ put $\delta_s$ equal to the maximum over
roots and the two columns of the cost of the terms
of integer charge different from the charge of that
column. Use the output norm in inverse (2) and its
prescribed bare interpretation. Then $\delta_N=0$.
With the input exponent bounded by that output
exponent, the following estimate holds at every step:
$$
 \begin{aligned}
  L^3\max_{o,\sigma}
       \|(B_s^o e_\sigma)_{\ne2\sigma}\|_A
      &\le (C_A/L)\delta_{s+1}
                    + C_{L,h}e^{-c_L S_{x_s}^2},\\
  \|\operatorname{off}(L^3 M_s)\|
      &\le (C'_A/L)\delta_{s+1}
                    + C'_{L,h}e^{-c_L S_{x_s}^2}.                  \tag{2}
 \end{aligned}
$$
Here $e_\sigma$ is the corresponding coordinate vector,
$\sigma=+1,-1$, and $\operatorname{off}$ deletes
the diagonal. Indeed $P_3 U_{s+1}^u=1$ as a matrix,
and $P_3$ respects **integer** charge. A two-slot
reading of the wrong part can only be the opposite
coordinate, which is zero in that column. Apply the
second line of linear (1) to this whole wrong part.
It costs $C_A L^{-4}\delta_{s+1}$ before multiplication
by $L^3$. Use [the integer estimate (2)](overlap_charged_charge_dec25.md)
and inverse (2) on the remaining part. The average
over the $L^4$ children costs one. The second line
now uses the bounded reading, including $h^2$ already
paid by the norm.

Both $L^3 M_s$ and its inverse have norm at most two,
and the diagonal entries have modulus at least $3/4$.
Subtract the inverse diagonal matrix from the inverse
by the resolvent identity. Its norm difference is
at most $(8/3)\|\operatorname{off}(L^3 M_s)\|$.
Using $\|L^3 B_s^o\|_A\le C$ from inverse §1 in
$U_s^o=(L^3 B_s^o)(L^3 M_s)^{-1}$ gives
$$
 \delta_s\le (C''_A/L)\delta_{s+1}
                     + C''_{L,h} e^{-c_L S_{x_s}^2}.
$$
The coefficient $C''_A$ is fixed before $L,h$.
Take $C''_A/L\le1/2$ as allowed there. By monotonicity
of $S_{x_j}$, (2) yields
$$
 \boxed{\displaystyle
    \delta_s+\|\operatorname{off}(L^3 M_s)\|
                      \le C_{L,h}e^{-c_L S_{x_s}^2}.}               \tag{3}
$$
No iteration of a fixed multiplicative error on a
nonzero principal reading is used in (3).
## 3. Products of arbitrary length

Use the Euclidean operator norm on the two
orientations. By (1) write $L^3M_s$ as a scalar
$r_s>0$ times a diagonal unitary plus the
off-diagonal matrix, where $r_s=|(L^3M_s)_{++}|$.
Put $\epsilon_s=\|\operatorname{off}(L^3M_s)\|/r_s$.
After the same delay $\epsilon_s\le1/2$. For the
smallest singular value $s_{\min}$ the triangle
inequality gives
$$
 r_s(1-\epsilon_s)\le s_{\min}(L^3M_s)
                \le \|L^3M_s\|\le r_s(1+\epsilon_s).
$$
The condition number is the product of the norm
and the norm of the inverse. It is unchanged under
inversion and submultiplicative. Thus
$$
 \boxed{\displaystyle
   \|C_{t,s}\|\,\|C_{t,s}^{-1}\|
     \le \exp\left(4\sum_{\substack{s\le j<t\\\mathrm{levels}}}
                      \epsilon_j\right)
     \le \exp\left(C_{B,L,h} x_s^{-B}\right)}
                    \quad(0\le s\le t\le N,\ B>0).                 \tag{4}
$$
Indeed $\log((1+u)/(1-u))\le4u$ on $[0,1/2]$,
and $\exp(-c_L S_x^2)\le C_{B,L} x^{-B-1}$
since $S_x=\exp((\log\log x)^2)$.
Sum on $x_j=x_s+(j-s)\ell$ by the decreasing
integral bound $x_s^{-B-1}+x_s^{-B}/(B\ell)$.
No assertion about convergence of the product
of the $r_j$ is required.

In particular the original two principal columns
in [inverse (7)](overlap_division_inverse_dec24.md)
span the pure chiral probes at their **full**
operator norm with uniformly bounded reference
coefficients. Explicitly, on the charged block
$$
 \begin{aligned}
   C_{N,0}\big(\|C_{N,0}\| C_{N,0}^{-1} e_\sigma\big)
         &= \|C_{N,0}\| e_\sigma,\\
   1\le\|\|C_{N,0}\| C_{N,0}^{-1}e_\sigma\|
         &\le \exp(C_{B,L,h}x_0^{-B}).
 \end{aligned}                                                     \tag{5}
$$
These are comparisons within the fixed prescription
for all six columns. In particular there is no
extra division by a growing condition number.
The comparison retains the physical volume per
site and the $h^{-2}$ on the stencil. A fixed
choice of chiral orientation at the reference
level still uses the exact product in inverse §3.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
