# The conserved line and three distinct odd residues

OpenAI Codex, 2027-01-01. Use [the two rows](deletions.md)
and [the projection estimate](nulls.md) on the common
zero-mass integral. We adapt [the channel argument §§3–5](../../research/overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
and [the opposite-charge estimate §3](../../research/overlap_adjoint_20261205/overlap_physical_current_breaking_dec26.md).
Use normalized reading coordinates at level zero throughout.
For a physical current multiply by the fixed conversion of
extension §1. The additional finite charge normalization will
have to be determined by matrix elements.

## 1. The full lattice rows

Use $G=\gamma(F)$ and $K_c=\sum\gamma_\mu\nabla_\mu$ of
ward §1. With $u=(h_Nt_N)^{-1}$, $\sigma=g_0^2/2$,
write in **operator order**
\[
 \begin{split}
 \mathcal E_1&=2u G^a(DX)^a,\\
 \mathcal E_2&=u\sum_{\nu,a}\gamma_\nu
    \{(E_\nu^a+\sigma K_{\nu a})X_o^a
                       -\sigma(\mathcal X_\nu^aD X)_o^a\},\\
 K_{\nu a}&=\tfrac12\operatorname{Tr}(\mathcal X_\nu^aD)
                 -\tfrac12 X^T C(\mathcal X_\nu^aD)X .
 \end{split}                                                       \tag{1}
\]
Here $\mathcal X$ acts only on $D$. These are deletions
(2) with the actual traceless clover and one centered
letter respectively. For the variation $\delta_f^q$ use
(3) there with the same multipliers in the combination
$\mathcal E_1-q\mathcal E_2$. Thus for each allowed $Y$,
\[
 \omega((\mathcal E_1-q\mathcal E_2)(f)Y)=\omega(\delta_f^q Y).
\]
For example the second variation before $-q$ has, inside
$-u\sigma\gamma_\nu$, the terms
$X_i\dot Y-X_i(\dot D X)_l\partial_lY-B_{il}\partial_lY+
X_i B_{lm}\partial_l\partial_mY/2$ for $i=(o,a)$ with
the indicated spin. This retains the inner trace and
one-slot correction. For uncentered initial words restore
all contractions of occupied §2, including ones crossing
the marked insertion. They arise by commuting each
$-C^{-1}X^\dagger$ to the bra in the original expression
of ward §4. An internal cubic contraction gives exactly
the trace and one-slot terms of (1) by deletions §1.
The relative sign of the cubic reverses in field order.

Take $S,T$ of short_rank §3 here with $X$ for the spinor.
Use the three raw representatives
\[
 O_1=u\partial^c_\mu S_\mu,\qquad O_2=u\partial^c_\mu T_\mu,
 \qquad O_3=u\gamma_\nu(\nabla_\mu F_{\mu\nu})^a X^a ,
\]
where $\partial^c$ is the centered lattice difference
without division by $a_N$. Write $E^W=-\mathcal X S_W/2$,
$E^w=E-E^W$. The six parts of
$b=\mathcal E_1-\mathcal E_2-O_1$, before the factor $u$, are
\[
 -R_p,\quad -R_b,\quad
 \gamma_\nu(\nabla_\mu F_{\mu\nu}-E_\nu^W)^a X^a,\quad
 -\gamma_\nu E_\nu^{w,a}X^a,\quad
 G^a((2D-K_c)X)^a,\quad
 -\sigma\gamma_\nu\{K_{\nu a} X_o^a-(\mathcal X_\nu^aD X)_o^a\}.
                                                                    \tag{2}
\]
This follows by the exact product rule of ward (1). Separate
the Wilson piece before differentiating the collar as in
deletions §3. For plus output spin the first four pieces
have charge $-1$, the fifth has $-1,+1$, and the last
can also have charge $-3=3$ modulo six. The term with
three negative letters in the last piece has this residue.
Use the opposite residue on the **whole** spectator.
For negative output interchange the signs by reflection.

## 2. Which readings survive

The equivariant spinor readings through total weight $9/2$
for plus output, even under colour conjugation, are
\[
 \begin{array}{c|ccc}
    \text{residue}&7/2&7/2\text{ on a first profile derivative}&9/2\\
    -1&0&2&3\\
    +1&1&0&0\\
     3&0&0&0 .
 \end{array}                                                       \tag{3}
\]
Indeed use the two plane orbits of mixing §2. A plus-output
map for proper rotations extends to the reflected pair
of maps by transmitting it with any one reversal. The
result is independent of that reversal because two differ
by a proper rotation. Hence the full Clifford count can
be used on the pair. $GX$ has equal chiralities, whereas
the first derivative types have opposite chiralities.
The two derivative-on-slot orbits are independent. Of
the derivative-on-curvature types the three-blade is
zero by the linear Bianchi identity. The remaining
one gives $O_3$. The slot parts of $O_1,O_2$ distinguish
the complementary and incident indices, giving a basis.
For the cubic the $d$ tensor is odd, and the full
$f$ count on equal sides **before** axial selection is
zero by mixing §3. In particular the last row of (3)
does not follow just from the charge. All other colour
sectors remain in the spectator list.

At charge $-1$ use coordinates $(v;x)$, respectively on
$u(S,T)_\mu$ tested on $a_N\partial_\mu f$ and $O_1,O_2,O_3$
on $f$. Use these as the bare lift for this five-dimensional
calculation. They have the stated readings by the leading
Taylor calculation and no lower readings. At weight $7/2$
use exactly the bare lift of jets §2. This specialized
choice on $9/2$ is used only for extracting a divergence
in (1). It can also be used as the corresponding right
inverse since it differs from any other by zero readings
through this order. The power bound in nulls (1) holds
for the new lifts. In fact after summing children the
leading map on all five entries is
$L^{-1/2}(t_s/t_{s+1})(h_s/h_{s+1})$ by jets (1), with
error $C_jL^{-3/2}$ in $a_s$ units. A constant part of
the shifted linear profile contributes only the lower
reading error and its shift is bounded. On zero readings
the constant part costs $L^{-11/2}$ per child, the linear
part $L^{-1-9/2}$ and the rest $L^{-2-7/2}$. Define
the next lift by multiplying the transported columns by
the inverse of their readings. Its bound follows by
splitting off the compact stencils as in jetmaps §2,
with the remaining norm multiplied by $C_j/L$. All
choices commute with the symmetries by changes §1 and
the root averages of jetmaps. The scalar and two-slot
unmarked resets do not act on these odd labels.

## 3. A nonzero limiting direction

The readings of the two negative-charge rows of (1) at
$N$ are
\[
   (0;1,0,1)+O(\epsilon_N),\qquad
   (0;0,0,1)+O(\epsilon_N),\qquad
 \epsilon_N=t_N+g_0^2h_N^2/t_N+6\kappa/\beta_{\rm bare}.
\]
The first is $O_1+O_3$ by Clifford multiplication and
Bianchi on linear jets. The second uses deletions §4 with
the nonzero quadratic collar correction. Each piece of
(2) separately has readings $O(\epsilon_N)$ in this
channel. In the product term one difference vanishes
on each test. Averaging the clover gives the center
curvature on linear curvatures and the Bianchi identity
is exact there. The Wilson term has the same response
to this order. The kinetic symbol has a second-order
zero. For the last term both the two extra slots and
the one-slot terms obey the stated bound.

Use the effective vector of nulls §1 on each of these
rows, with $r=0$. The error relative to each bare reading
is at most $L_N^{-9/10}$. Denote the vectors of (1) by
$w_1,w_2$. Put
\[
 q_N=x_3(w_1)/x_3(w_2),\qquad
 w=w_1-q_N w_2,\quad p=(x_1(w),x_2(w))-v(w).
\]
Then $x_3(w)=0$ and
$|q_N-1|+|p-(1,0)|\le C(\epsilon_N+L_N^{-9/10})$.
All estimates to this point are uniform in the period.
By summation over the AP lattice the inserted $D_Nw$ equals
\[
               -a_N u\sum_o p\cdot(S,T)_\mu(o)
                      \partial_\mu f(a_No)+\mathcal R_N(f),
\]
where $\mathcal R_N$ is a sum of the same normalized
currents on tests of order $a_N^3$ in every fixed smooth
norm. This equation retains the centered difference
exactly in the remainder.

Let $A_N=a_0^{-4}\mathcal L_{N,0}^{-1}$ on the lowest
odd block, the map from raw sums to reference coordinates.
At each step the singular values of the forward sum
lie between $L^{1/2}/4$ and $4L^{1/2}$ by jetmaps (3).
Hence $c_\eta m_N^{1/2-\eta}|z|\le|A_Nz|
\le C_\eta m_N^{1/2+\eta}|z|$ for all $\eta>0$,
$m_s=M_{0,s}$. This also holds on the two current
multiplicities by equivariance, changing fixed constants.
Set $\Lambda_N=|A_Np|$, $u_N=A_Np/\Lambda_N$ and
$\lambda_N=1/(a_N\Lambda_N)$. Thus
$\lambda_N\le C_\eta m_N^{1/2+\eta}$.

For
\[
 G^-=\lambda_N\big((\mathcal E_1-q_N\mathcal E_2)^{[-1]}
                                                        -D_Nw\big)
\]
nulls (4) holds at $\bar w=9/2$. By nulls (5)–(6)
$-\lambda_N D_Nw$ tends to zero beside all separated
polynomial and centered auxiliary lists with internal
collisions. The profile error after conversion costs
$C_{d,\eta}a_N^{2-2\eta}$ there. Thus at each fixed side
along a subsequence, and then in infinite volume, the
current with unit direction $u_*=\lim_d\lim_N u_N$
has zero divergence at separation. Reality in a real
Clifford basis follows from the quaternionic conjugation
on spin components of changes §1. In fact the antilinear
spin map commutes with every blade and both contractions,
and fixes the real coefficients of the starting basis.
Thus the two coefficient vectors have real entries in
this basis. Reflection supplies the other output. Apply
whole §2 as in nulls §3 to include separated measured
spectators. By short_rank §§2–3 the line is nonzero,
unique and has the free $S$ direction in the specified
small-scale coordinates. These conclusions concern the
mixed current. A small bare coefficient of $T$ alone
does not bound its normalized contribution.

## 4. The other two components and all polynomial collisions

For residue $3$ there is no reading. Thus each row in that
residue obeys (2) of nulls with zero effective vector.
After multiplying by $\lambda_N$ it has (4) of nulls.
For charge $+1$ apply the same construction to either
equation separately. There is a single possible effective
vector $y$ multiplying the raw sum $u GX_+$. Decompose
the row into this sum and a remainder $Q'$ obeying nulls
(2) with $\bar w=9/2$. Only the lowest block occurs in
the lift of $y$.

Use (2) of short_rank and the rescaling argument there
on the nonzero reference label $GX_+$. There is a fixed
positive-time smearing with strictly positive limiting
reflected norm for this direction. Indeed the limiting
normalization on this one-dimensional multiplicity at
any fixed interior level is invertible. A single such
level and smearing suffice. Consequently for all large
selected $d$ and $N\ge N_0(d)$ the absolute value of the
pairing of the **raw** sum with its reflected raw sum is
at least $c_\eta m_N^{1-2\eta}$ by the lower bound on
$A_N$. The fields have zero mean. Test the whole row
against this reflected sum. The full value is exponentially
small by nulls (5). Its remainder paired with the same
sum costs at most $C_{d,\eta}m_N^{-1+2\eta}$. To see
the last exponent, (2) of nulls gives the array bound
$C_\eta m_N^{-3/2+\eta}m_s^{3/2}$, and the second sum
costs at most $C_\eta m_N^{1/2+\eta}$ times ordinary
reference arrays. In a separated two-label term the
extra polynomial in $m_s$ is paid by the traversal in
extension §4 at every sufficiently high $s$. Lower steps
cost fixed constants. Thus
\[
                 |y|\le C_{d,\eta}m_N^{-2+4\eta}.
\]
Multiplying by $\lambda_N$ and transporting the lowest
block down to $s$ costs at most
$C_\eta m_N^{1/2+\eta} M_{s,N}^{1/2+\eta}$ in addition.
For $\eta$ small this is within nulls (4) after the bound
on $y$. There is no use of analyticity in a mass or a
symmetry under changing the sign of a mass.

We can now apply (7) of nulls to $G^-$ and also to
$\lambda_N\mathcal E_i^{[+1]}$ and
$\lambda_N\mathcal E_i^{[3]}$ individually. For example
put $\mathcal J_N=-\lambda_N D_Nw$. The resulting formula is
\[
 \begin{split}
 \omega(\mathcal J_N(f)T_N(O)Y)
   ={}&-\lambda_N\omega((\delta_f^{q_N}
                        [T_N(O)Y]^{[+1]}))\\
      &-\sum_{J\ne\varnothing}\pm
            \omega(c_N^{G^-}(J)T_N(O_{J^c})Y)+O_d(a_N^{1/20}).
 \end{split}                                                       \tag{4}
\]
Here $Y$ is separated as there. One may omit variations
on $Y$ at exponential cost. The left side uses the full
centered profile difference and has no joint subtraction
with $\mathcal J_N$ yet. In particular (4) alone does
not identify the finite transformation at a coincidence.
Likewise the parts of the other two charges have just
the variations and contact subtractions, with the
corresponding opposite charge in the tested word. Every
piece of (2) of charge $-1$ separately admits the same
remainder estimate after subtracting **its own** effective
lift before normalization. The subtraction from the
complete current row uses their actual sum and the
correction $(1-q_N)\mathcal E_2^{[-1]}$.

For a contact of output weight $w'$ and $l$ profile
derivatives, write $w_J=9/2+\sum_J(\Delta_i-4)$.
Its order is $w'+l\le w_J$ with coefficient in physical
microscopic units at most $C_{d,\eta}
a_N^{-(w_J-w'-l)-\eta}$. This follows by (2) of extension
at the initial end, conversion by $a_N^{w'-4}\rho_N^l$
and absorption of the fixed powers of $t_N,h_N,b_N$.
For numbers sum the Taylor coefficients over the levels
with the same bound, since each level costs
$C_{d,\epsilon} m_s^{w_J-l+\epsilon}$. The following
selection rule matters for SU(3). For an output monomial
with $k'$ letters, $k'_-$ negative letters and $D'$
derivatives, and inputs of definite types, use
\[
 \begin{split}
 k'-2k'_-&\equiv c+\sum_{i\in J}(k_i-2k_{i,-})\pmod6,\\
 k'_-+D'+l&\equiv\sum_{i\in J}(k_{i,-}+D_i)\pmod2
 \end{split}
\]
for plus output of the marked row of charge $c$. The
second rule uses the lift $\Gamma$ of inversion on all
four axes, acting as $+1$ on that output. The number of
letters has fixed parity. Both rules apply also to scalars.
An axial change of six can change the negative-letter
parity. Thus a dimension-parity restriction deduced
using order four in the two-colour calculation cannot
be substituted here. Our estimates retain every allowed
lower coefficient. For instance an input pair of two
positive letters and the marked charge $-1$ can have
a positive single-letter output with one curvature at
weight $7/2$, exactly the marginal weight. With higher
inputs a direct calculation of the admissible lower
expressions is required before using a current algebra.
