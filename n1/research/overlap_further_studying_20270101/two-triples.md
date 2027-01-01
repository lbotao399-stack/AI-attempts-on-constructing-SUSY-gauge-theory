# Two short paths with a common pair subtraction

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Keep the hypotheses, direction and
notation of [Displaced pairs](displaced-pairs.md), including $p=0$.
We will need two triples from the same four labels $S,S,X,X$.
All expansions refer to the physical separated functional.

## 1. An integral representative

Write $A,B,E$ for three consecutive even labels. Place the first
and last at $a,c$ with $|c-a|\asymp T$ and $(c-a)\cdot e\gtrsim T$.
Move the middle from $x_0=a+se$ to $x_1=c-se$ along the straight
segment, $s=T^{1+\rho}$ with small fixed $\rho>0$. We use
\[
 \begin{split}
 \widehat G_{ABE}={}&\widehat P_{AB}(s)(x_0)\widehat E(c)
     -\widehat A(a)\widehat P_{BE}(s)(c)\\
     &+\int_{x_0}^{x_1}\widehat A(a)
               (I_{dx}\widehat B)(x)\widehat E(c).                 \tag{1}
 \end{split}
\]
The two occurrences of $P_{SX}$ in the two triples are the same
local expression translated to different points. Put
$w=w_A+w_B+w_E-1/2$. The first triple is expanded at $a$, the
second at $c$. We will use the following assertion for any fixed
nonnegative additional order $L$. First choose $\rho$ sufficiently
small depending on $L$, then $K$ sufficiently large in Displaced
pairs, and use small power slacks.

The zero-form expansion $G$ through $w+L$ has coefficients
at dimension $w+j$ bounded by $C T^{j-\delta}$ with any
prescribed small $\delta>0$ by these choices. Its projection
through dimension $w$ to **top** cohomology in the specified
symmetries tends to
\[
 \begin{array}{c|c|c}
 ABE&w&\text{class}\\ \hline
 SSX&25/2&(\Delta/d)\,Y\\
 SXX&33/2&((m c_{\!F}-l b)/d_U)\,U .
 \end{array}                                                       \tag{2}
\]
Here $c_{\!F}$ denotes the coefficient called $c$ in
[Second arrow](second-arrow.md), $SF=c_{\!F}W$.
In particular the second answer is $-J/(u d_U)$.
A projection of an almost closed top means any fixed linear
extension of the cohomology projection from top cycles. The
distance to the kernel on the respective top goes to zero.
We also have, as local coordinates through $w+1/2$,
\[
       q G_{\le w}=
       \begin{cases}
       -\xi X(a)+O(T^{1-\delta})&SSX,\\
       O(T^{1-\delta})&SXX .
       \end{cases}                                                  \tag{3}
\]
Here and below the coordinate of a field at the chosen expansion
center is denoted by that field.

## 2. Variation before taking a top coefficient

Use the full separated variation and (2) of Displaced pairs.
Before expansion we obtain
\[
 D\widehat G_{ABE}=
      -{\cal R}_{AB}(x_0)\widehat E(c)
                +\widehat A(a){\cal R}_{BE}(c)
                +\text{pair errors}.                              \tag{4}
\]
Indeed the variation under the integral is the differential of
the moving field. The upper endpoint cancels the second product
variation, the lower endpoint the first. For a fixed distant test,
a plane between the short pair and the third field has margins
comparable to $T$. Choose tests on the third-field side. The
reflected error (3) there costs a fixed power of $T^{-1}$ times
$(s/T)^K$ using §3 there. This gives arbitrary precision by
increasing $K$. The plane and detecting family can be chosen
separately for each endpoint, by comparing local expansions
as detailed below.

Expand (1) in form degree $h$ through $w+h/2+L$. The integrated
triple has relative separation at least a constant times $s/T$.
Its centered coefficient of excess $j$ costs
$C T^{j-\epsilon}(T/s)^{B_L}$ by
[Unequal distances (1)](unequal-scales.md) and the path length.
The error has this bound at $j=L+1$. In either endpoint term
an excess $i$ in a pair primitive costs
\[
                 C s^{i-\epsilon} T^{j-i-\epsilon}.                \tag{5}
\]
This follows by the ordinary expansion of two local fields at
comparable distance $T$, also when the center is displaced by
$O(T)$. The lower bound on $i$ is fixed, independent of $K$.
Negative excess therefore costs only $T^{-O(\rho)}$ extra.
The identical bounds hold on varied fixed tests. They give the
claimed estimates by choosing $\rho B_L$, the loss for negative
$i$, and $\epsilon$ sufficiently small. Constants may depend
on the final cuts. The zero-form word is odd, so has no unit
coefficient. In positive form degrees keep any scalar exactly.
Its size is immaterial since both $q$ and translations kill it.

To compare the variations in (4), move them onto fixed tests and
back by the charge and simultaneous translation identities. Each
endpoint difference between the varied primitive product and
the corresponding actual triple minus residue product has a local
expansion through the varied order. Estimate the difference on
its own separating family by the reflected estimate above. The
raw triples at the endpoints obey the same unequal-distance
estimate, taking $B_L$ for all these lists. By separation each
local difference is $O(T^{L+1-\delta})$. This comparison takes
place on fixed cuts, including the unit, and allows the two
different planes. For the integral the endpoint identity holds
on every fixed test. Together these facts prove (4) in local
coordinates to that precision. Dropping positive excess then
costs $O(T^{1-\delta})$ since $D$ does not increase excess.
The zero-form part gives (3) by Taylor expansion at the center.

## 3. Reading the second descendant

On the top of (4) the entire term $-\xi\widehat X(c)$ tends
to zero, since it has six units less dimension than the assigned
bound, also in positive form degrees. Each remaining term is a
two-form times a product of ordinary closed fields. Their top
projections are the sphere products up to $o(1)$. For detail,
the two fields are distance comparable to $T$ apart. Change
the direction on a sphere by moving a descended field, using
Displaced pairs (5). The change is a $q$-boundary through the
prescribed order up to $O(T^{1-\epsilon})$ by expanding the
integral and testing its variation. For $XX$ one may also
translate the two points together to put one at the center,
using both first descendants along a segment of length $O(T)$.
For $SC$ move $C$, for $CX$ move $C$, and for $SF$ move $S$.
Thus no descent of $F$ is needed. The angular products have
the claimed top readings by Filtered multiplication (3) and
graded commutativity. This argument keeps the physical $q$
on all lower components until the final projection.

Consequently the two top obstructions of the zero-form sources
are
\[
           (lu-kp)Z,\qquad (m c_{\!F}-l b)W .
\]
Project the total equation at weight $5/2$ or $9/2$ and the
source charge, with the shifts of the form generators included.
Its first two equations are the cycle and first descent equations
up to vanishing errors. On fixed finite top spaces replace the
two coefficients by an exact solution at a cost of the same
order, by a linear inverse on the image of this combined system.
The two-form primitive in the last equation contributes only a
boundary. The two isomorphisms of
[Translation obstruction](translation-obstruction.md) and
[Second obstruction](second-obstruction.md) now give (2).
The result concerns the measured physical coefficients and
does not assign the value of $p$ on the continuum trajectory.
