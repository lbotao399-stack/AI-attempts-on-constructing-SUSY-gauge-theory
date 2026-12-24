# A necessary mass window from the odd transfer energy, including negative bare masses

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.3.3, B08.3.5, B08.4, B08.5, C18, D08 and E07.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [odd §§1–2](wilson_zero_volume_odd_dec24.md) at
**58788a27610c6f3794096e4a419f2fe217dbc45f**,
[subdivision (1)–(5)](wilson_subdivision_signed_dec23.md),
blob **04b89ffcff9b7399a0067cdd8845ef04055856a7**,
and [moving exclusion §§2–4](wilson_moving_exclusion_dec15.md),
blob **1404a44f59046f1b6c84db17166b9c9de54104bd**.
The nonnegative probability argument of odd §1 need not
apply at the masses considered here. A parity trace comparison
at one cubic period would also give an uncontrolled entropy
term on taking a root. We use an independent long thermal
period **within** the range of the sign comparison.

## 1. Statement for the ground spectrum

Take $\beta=4/g^2$, $g>0$ sufficiently small, with
$\epsilon=g^{1/6}$, $\rho=\epsilon^{-2}$ and
$R=\lfloor1/g\rfloor$ as in
[the subdivision form (1)–(4)](wilson_subdivision_form_dec23.md),
blob **ded9f5a3fd775c02fae8d00137176c5e21522fe3**.
Use its constant $C_*$ and the original
[coefficient $\alpha_*=2G_0+4I_W$](wilson_residual_symbol_dec13.md).
For arbitrary spatial periods $L_i\ge4R$ with
$V_s=L_1 L_2 L_3\le\exp(\epsilon^{-19})$, set
$$
 \begin{aligned}
 h_0&=(\alpha_*-C_*\epsilon)g^2,\quad d=\epsilon g^2,\quad
      b=m+h_0-d,\qquad -h_0+d\le m\le C_0 g^2 .
 \end{aligned}
$$
Here $C_0>0$ is arbitrary and fixed. The spatial gauge links
and spin are periodic. For the original spatial transfer,
its neutral maximum $\lambda_0$ and its odd neutral maximum
$\lambda_-$ as in odd §2,
$$
 \boxed{\displaystyle
       -\log(\lambda_-/\lambda_0)\ge\log(1+b)
             \ge m+\alpha_* g^2-C g^{13/6} .}                     \tag{1}
$$
In fact the first lower bound below is strictly positive
also at $b=0$. This is an energy difference in lattice
units. The spatial upper bound includes every fixed
logarithmic coupling family with $\log V_s=O(1/g^2)$.
It does not include arbitrary spatial volumes at one fixed
negative mass.

## 2. Sign comparison on the long cylinder

Choose the auxiliary time length
$M=4\lceil e^{2\epsilon^{-19}}/4\rceil$ and $V=M V_s$.
Use the original thermal and periodic-time integrals
at this length. Divide each axis into integer intervals
with lengths in $[R,2R]$. Apply the subdivision box tests
independently of which spin signs are being compared.
For a set $S$ of boxes write $P_S$ for its site projection,
$n_S$ for its total number of sites, $G$ for no failure
and $\Omega_S$ for exactly that failed set. On any field
with all failures in $S$ take $D_S=D_W(0)+h_0P_S$ and
$K=\operatorname{Re} D_W(0)$. From the local form,
$$
          K+h_0P_S+2\rho D_S^\dagger D_S
                           \ge(h_0-2\rho h_0^2)1 .
$$
This holds with all unit phases on the seams, because
the internal tests are on contractible boxes. For a
perturbation $\|E\|\le b+d/4$ and $f=(D_S+m+E)u$,
$$
 \begin{aligned}
 \langle u,(K+h_0P_S)u\rangle
      &\le |\langle u,f\rangle|+(h_0-3d/4)\|u\|^2,\\
 \|D_S u\|^2&\le 2\|f\|^2+2(|m|+b+d/4)^2\|u\|^2,\\
 (d/2)\|u\|^2&\le |\langle u,f\rangle|+4\rho\|f\|^2 .
 \end{aligned}
$$
In the first line keep the **signed** real mass. The last
line uses $\rho g^4/d=\epsilon^9$ and the fixed $C_0$.
This verifies the extension through small positive masses
as well. The shifted inverse has norm at most $4/d$,
and on a projection $P'$ on $n'$ sites
$$
      \|P'(D_S+m+E)^{-1}P'\|_{\rm tr}
                             \le C\epsilon^{-2} n'.                 \tag{2}
$$
For the period check in moving exclusion (3), the scalar
walk diagonal at time $t$ in each direction of period $L$
is bounded by $C((1+t)^{-1/2}+1/L)$ by the Gaussian series.
Each length is at least $4R$, so for the product of the
four directions integrate
$C((1+t)^{-2}+g^4)e^{-g^2 t}$ to get a uniform bound on
the diagonal of $(K+g^2)^{-1}$ by path domination.
The weighted inverse bound
$\|(K+g^2)^{1/2}(D_S+m+E)^{-1}(K+g^2)^{1/2}\|
\le C\epsilon^{-2}$ follows as in moving exclusion §2 from
the displayed inequalities and $\|K+g^2\|\le9$. The two
Hilbert–Schmidt factors give (2).

At a real sign $\eta$ write $p_{\eta,S}$ for the divided
shifted Pfaffian. It is positive by continuation upward
in mass and (2). With the boxes outside $S$ passing,
it is positive for every assignment of internal links in
$S$. The log variation per unit link chord costs
$C\epsilon^{-2}\le\epsilon^{-17/8}$ by (2) on two endpoints.
Thus the conditional hypotheses of
[the box comparison §1](wilson_subdivision_gaussian_dec23.md),
blob **f702be0ab4223ca37a00ac46fee15bf95df05db5**,
hold. Use subdivision form (2) on these boxes with
arbitrary exterior. The probability all specified boxes
fail under the shifted positive multiplier is bounded by
$e^{-c\epsilon^{40/9} n_S}$ by successive conditioning.
All pass with probability at least $1/2$ since
$$
    \log V\le3\epsilon^{-19}+1,\qquad
    \epsilon^{40/9} R^4\ge\epsilon^{-176/9}/16,\qquad
    19<176/9 .
$$
The same union bound with multiplier one gives positive
measure to $G$. Compare the two conditional integrals and
use (2) to add the shift on $G$ or remove it on $\Omega_S$.
The determinant modulus costs at most
$e^{C g^2\epsilon^{-2} n_S}$ in either indicated direction.
Thus as in subdivision (5), for each fixed $A_0>0$,
$$
 \begin{aligned}
 \sum_{\substack{S\ne\varnothing\\{\rm box\ sets}}}
     e^{A_0g^2\epsilon^{-2} n_S}
        \int_{\Omega_S}p_{\eta,S}\,d\mu_{\rm g}
       &\le V e^{-c'\epsilon^{-176/9}}\int_G p_\eta\,d\mu_{\rm g},\\
 Z_\eta&\ge(1-V e^{-c'\epsilon^{-176/9}})\int_G p_\eta\,d\mu_{\rm g}.
 \end{aligned}                                                      \tag{3}
$$
Here $g^2\epsilon^{-2}=\epsilon^{10}$ and the sum of the
residual products is bounded by
$2[(1+e^{-c''\epsilon^{-176/9}})^V-1]$. The boundary face
cost in the local comparison uses only the individual box
sides. No comparison along an entire spatial or temporal
boundary has been used in (3).

## 3. Recovering the exponential winding factor on every field

For the two time signs set $q=(1+b+d/4)^{-M}$.
Distribute the modulus of a seam variable $w$ by diagonal
similarity over all $M$ temporal slices. On
$q\le|w|\le q^{-1}$ the change in the unitary-phase stencil
has norm at most $b+d/4$ by the complementary time hop
projections. Hence the shifted determinant has no root
there and (2) holds after similarity. As in odd §1 the
Laurent exponents have absolute value at most $12V_s$.
Since $V_s q\to0$, the root estimate gives
$$
           |p_{{\rm a},S}/p_{{\rm p},S}-1|\le C V_s q .
$$
The reverse ratio satisfies the same bound. To keep $q$
also on fields with failures use moving exclusion §4.
For precision, write $D_S(w)$ with that seam and put
$$
   \Delta(w,z)=\det(1-z h_0 P_S(D_S(w)+m)^{-1}P_S).
$$
The projection commutes with the similarity. By (2) this
analytic function in the annulus has modulus at most
$e^{M_*}$ for $|z|\le2$, with
$M_*=C g^2\epsilon^{-2}n_S$.
Its difference at $w=\pm1$ costs at most
$4q e^{M_*}/(1-q)$ by Laurent coefficients.
For the two Pfaffian polynomials $p_\eta(z)$ with remaining
shift $(1-z)h_0P_S$, the difference of their squares has
modulus at most $C V_s q e^{M_*} p_{{\rm a},S}^2$ on this disk.
Divide by the sum of the polynomials normalized to be one
at zero. That divisor has modulus at most $e^{M_*/2}$.
[Polynomial division (2)](wilson_defect_exterior_dec13.md),
blob **0c714bb29691da2bb622e73988fe60d271efcd0e**,
gives at $z=1$
$$
       |p_{\rm a}-p_{\rm p}|
                   \le C V_s q e^{5M_*/2}p_{{\rm a},S}.
$$
The unshifted Pfaffians here may vanish or have either sign.
Integrate by (3), including the empty set, to get
$$
     2p_-=1-Z_{\rm p}/Z_1
       \le Z_1^{-1}\int |p_{\rm a}-p_{\rm p}|\,d\mu_{\rm g}
                            \le C V_s q .                           \tag{4}
$$

## 4. From one thermal period to the actual ground level

The physical one-step transfer is independent of $M$.
For its largest eigenvalue we have
$\lambda_0\ge e^{-C(1+\beta)V_s}$. Indeed in the kinetic
centering test the invariant constant gauge wavefunction
times the empty Fock state. Every one-link kinetic constant
eigenvalue is at least $e^{-2\beta}$ in deficit units.
The spatial weight is at least $e^{-6\beta V_s}$ and
the canonical Fock density has the lower bound of
[pressure (3)](wilson_signed_pressure_dec12.md).
Also $\operatorname{Tr}_{\rm phys}\mathcal T\le e^{C V_s}$.
For this upper bound the full gauge convolution has trace
one in deficit units before the fermion factor of dimension
$2^{6V_s}$. The Fock multiplication has norm at most
$e^{CV_s}$ by the same two skew exponentials of pressure §2
and the upper spectral bound on $B_m$. Thus
$$
    (\lambda_-/\lambda_0)^M
       \le p_-\,\frac{\operatorname{Tr}_{\rm phys}\mathcal T^M}
                        {\lambda_0^M}
       \le C V_s q\,\frac{\operatorname{Tr}_{\rm phys}\mathcal T}
                          {\lambda_0}.
$$
The $M$th root therefore gives
$$
   -\log(\lambda_-/\lambda_0)
       \ge\log(1+b+d/4)-C(1+\beta)V_s/M
       \ge\log(1+b)+d/16 .
$$
The last error is smaller than every positive power of
$g$ and $b=O(g^2)$. This proves (1), using
$\log(1+b)\ge b-b^2/2$. The argument also bounds every
odd static sector relative to the neutral ground by the
same right side before the last simplification, with
additional loss $\log(\dim R')/M$ for its static representation
$R'$, by inserting the character in (4).

In particular a family in these spatial sizes with
$|m|\le1/2592$, temporal spacing $a_t=o(g^{13/6})$ and a
uniformly bounded odd excitation energy in physical units
must satisfy
$$
                     m\le-\alpha_*g^2+C g^{13/6} .                  \tag{5}
$$
For positive masses outside the range of (1) use odd (3)
when the periods are multiples of four. For arbitrary
periods and $m>C_0 g^2$ the elementary bound
$\operatorname{Re}D_W(m)\ge m$ gives a root-free annulus
with $q=(1+m/2)^{-M}$ on every field. Take $M$ to infinity
at fixed spatial sizes in the positive comparison of odd §2.
For masses below the lower end of (1), (5) already holds.
The estimate is one-sided and assumes a bounded-energy odd
signal. It neither constructs that signal nor proves the
negative sign of the physical tuning numerator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
