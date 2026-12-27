# Overlapping currents with nested measured gluinos, auxiliary words and equations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the substitution order of Proposition 118.6 and
Lemma 118.7 on pp. 954–955, with the adjoint hypotheses,
currents, shared draws and elementary rows below.

* [Passage (1)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Source (1)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Variation (1)–(6)](overlap_coincident_marks_variation_dec26.md)
  **160edd862a88a456cf51389ea0c8aa5386b84e91**.
* [Squares (1)–(2)](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Amplitudes (3)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (1)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Auxiliary (1)–(5)](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Transport §1](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Paired (1)–(2)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Paths §§1–3](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Retained (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Contacts (1)–(3)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Sewing (1)–(2)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Joint §§1–3](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–3](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Family (1)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Fine contacts (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Marked (1)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Comparison §§1, 4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Line §§3–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

## 1. The joint comparison and its exception

Keep the fitted massless SU(2) adjoint Majorana overlap,
periodic links, all four spin directions antiperiodic,
the trivial center background and all saturated components.
Fix period $d$, observing level $s$ and any finite set
of positive ternary widths $u=3^j/32\le d/32$ of Joint.
Use the original spacing $a=a_N$, $M=a_0/a$ and
$y=x_N=x+(11/(3\pi^2))\log M$. Choose the two
normalized microscopic current marks of Source in
the prescription of Graph (4) with no separation
of supports. Keep the same sublist prescriptions.
Use all of the following simultaneously.

* The measured arguments $W$ of Graph, including the
  fixed requested grids, and the auxiliary arguments
  $A$ from $s$ through zero, with all output slots at
  $s$ available. Include the raw and centered auxiliary
  choices of Auxiliary §4 with both species present
  and their actual contacts.
* All measured gluino coordinates of Family (1) at
  the indicated widths, both noisy and noiseless,
  with ordinary sources $\eta$. Include the corrected
  equation rows with sources $\xi$ and the combined
  equation subtraction of Contacts (1). Use their
  stated physical units.
* The common vacuum denominator $\mathcal Z$, the full
  history $d\mu$ of Retained and original order relative
  to all other sources. We write the physical source
  coefficient first, with the permutation sign for any
  requested order.

Write $\nu$ for this joint measure on $(W,A)$ at
coefficient $\tau_1\tau_2$ of the two current sources,
retaining the other variables. Use $\nu_{s,N}^{12}$
for the centered **source-order** marginal on $A$,
including its full auxiliary output but no elementary
insertions. Let $H$ be product probability Haar on
the microscopic fundamental links. Use the elementary
polynomial of Block (2),
$$
       \widehat Z(W;\xi,\eta)
           =\exp\!\left(\xi^T F C^{-1}r+\tfrac12\eta^T N\eta\right),
       \qquad r=\sqrt a\,V^T\eta .
$$
Here $C$ is the charge matrix, $V$ stacks the ordinary
rows before $\sqrt a$, $F$ the equation rows before
$D$ and $N$ inside this quadratic form denotes the
shared birth matrix of Contacts. The pair entries
depend on $W$ by Block (3). In particular shared
births at distinct widths are not constants in the
measured links in general.

There is one further polynomial measure
$\mathcal R_{s,N}(\xi)$ on $(W,A)$, homogeneous
of degree **two in the equation sources**, specified
in §2. We prove coefficientwise
$$
 \boxed{\displaystyle
   \left\|\nu-\widehat Z(W;\xi,\eta)
       \left[(W_*H)\otimes\nu_{s,N}^{12}
                       +\mathcal R_{s,N}(\xi)\right]\right\|_{\rm TV}
                     \le C\exp(-c y^{1/5}\log y).}                  \tag{1}
$$
The total variation uses the full coefficient Hilbert
norm on the fixed auxiliary output. Use the sum of
the auxiliary source species on the centered output
on the right. In particular on every word with
**at most one equation** the full microscopic result
has the same limit on the fixed arguments as Joint,
including all its gauge tests, and the same four-space
limit on the local data of Volume. No equation count
restriction applies to the comparison in (1) with
its explicit extra term. We do not assume this
term tends to zero.

## 2. Exact replacement of a physical slot

At fixed links write $u_i^T\lambda$ for a singleton
current $O_i$ of Marked (5) with the specified
normalized coefficients. Write $O_{12}^{[2]}$ for
the field polynomial of degree two of the bilinear
$O_{12}$ of Graph (4), **before** applying the fine
centering. Its coefficients are numerical, both
letters at the same site with the color contraction,
by Comparison (1). The centered physical coefficient
in source order is the centering of the field polynomial
$$
       -(u_1^T\lambda)(u_2^T\lambda)
                      +O_{12}^{[2]}(\lambda)-w_{12}.
$$
In fact Marked (6) gives exactly the negative of
Graph (4) on this word. The number $w_{12}$ includes
all prescribed scalar corrections.

With $e=C^{-1}F^T\xi$ put
$$
 \begin{aligned}
       \mathcal Q(\xi)&=-(u_1^T e)(u_2^T e)+O_{12}^{[2]}(e),\\
       \mathcal R_{s,N}(\xi)
          &=(W,A)_*\!\left(\mathcal Q(\xi) T\,d\mu/\mathcal Z\right).
 \end{aligned}                                                      \tag{2}
$$
Here $T=\Phi(\Psi;B_s^T\zeta)$ is the **unmarked**
centered auxiliary output of Contacts (1), with
$\zeta$ denoting the combined auxiliary source.
This definition keeps the signs of the physical
two-label exponent. In particular the two equation
hits on the two rows have opposite sign to the
ordered product of the two shifted field factors.

To verify the shift use a dummy microscopic source
$\theta$ to generate all physical stencils by
extraction as in Transport §1. Put
$z_{\rm r}=B_s^T\zeta_{\rm r}$,
$z_{\rm c}=B_s^T\zeta_{\rm c}$ for the raw and
centered outputs and $z=z_{\rm r}+z_{\rm c}$.
After the combined equation subtraction, the
polynomial before extracting the physical word is
$$
 \begin{split}
   \widehat Z\ \exp\{&
       \theta^T C^{-1}(F^T\xi+r+z_{\rm r})
      +\xi^T F C^{-1}z+r^T C^{-1}z+\tfrac12r^T C^{-1}r\\
       &+z_{\rm c}^TC^{-1}z_{\rm r}
                           +\tfrac12 z_{\rm r}^TC^{-1}z_{\rm r}\}
                    \Phi(\Psi;\theta+r+z).
 \end{split}                                                       \tag{3}
$$
Indeed subtract the half form on $\theta+z_{\rm c}$
from the ordinary half form of the stacked sources,
keeping the specified equation contacts in Fine
contacts (2). A mixed form has coefficient one by
skew transpose and odd interchange. In particular
$\xi^T F C^{-1}\theta=\theta^T C^{-1}F^T\xi$.
If both field slots supply the equation factors
then the physical coefficient equals (2), by
extracting the original sources in (3). There
is no fine self contraction on these replacements.
Equivalently, for two rows the product of the
two terms $\tau_i u_i^T e$ gives
$-\tau_1\tau_2(u_1^T e)(u_2^T e)$. A scalar supplies
neither hit. The surviving letters in the other
terms remain in their actual centered order.
The calculation includes the obligatory top forms
of the occupied polynomial. No kernel direction
is supplied by the equation or the noise.

## 3. One grid for the remaining paths

After taking out $\widehat Z$, also set aside
$\exp(r^TC^{-1}r/2)$. Each entry of its exponent is
$O(a)$ and is a function of $W$, by Block (3). Suppose
$u_0$ is the least of the widths used. In the units
of Family (1), each site contributes $a^{5/2}$ to
an ordinary fine row and $a^{3/2}$ to an equation
row before $D$, times a signed tree transport.
Indeed these are respectively
$u^{5/2}b^{-1/2}b^{-2}$ and
$u^{3/2}b^{1/2}b^{-2}$ at $b=u/a$. On each
$u_0$ cell the transport of a larger width is the
one at $u_0$ preceded on the left by a connector
from its corner, by Blocking §3. This connector
uses $W$ alone and has norm one. Thus **all**
remaining endpoint estimates can be made on the
grid at $u_0$. The number of $u_0$ cells is fixed.
This move does not change the original birth
matrix already in $\widehat Z$. If the elementary
list is empty simply use Auxiliary (1).

Expand (3) after these two factors have been taken
out. Call each remaining elementary occurrence
a path and let $m$ count them. For that occurrence
write down the site weight before contracting with
the physical word or the auxiliary output:
$$
 \begin{array}{c|c}
  \text{occurrence}&\text{power of }a\\\hline
  r\text{ either in }\Phi\text{ or on a physical letter}&5/2\\
  \xi\text{ on a physical letter}&3/2\\
  r\text{ on an auxiliary letter}&5\\
  \xi\text{ on an auxiliary letter}&4 .
 \end{array}                                                       \tag{4}
$$
Here and for estimates of powers below allow a loss
$C_\epsilon a^{-\epsilon}$ for every $\epsilon>0$
on the fixed list. The last two lines include the
column estimate of Retained (7) at the common
site. Each further auxiliary half or cross form
costs $a^{1-\epsilon}$ by that same estimate in
the fixed output dimension. Keep the numerical
physical weights separate for now.

At fixed endpoints there are two types of estimates.
For a path available in the sense of Paths use
Source §2 with $D_*=\lceil y^6\rceil$, for any
requested positive power of $a$. Indeed the full
site expansion of Graph (2) at this use costs at
most a fixed power of $1/a$, including the scalar,
the fixed output contacts at their sites, and
the $m$ endpoint sums. At fixed first output the
extra entries of $B_s$ at a given site read only
a first window there, as in Block §3. The number of
slots and such windows in each term is bounded.
Use the appropriate exclusions in the available
stretch for that term alone. Its single adjoint
mean vanishes. All other products and tests act
on the complement. This argument works with
site equalities imposed, including two contacts
on one bilinear. Take the requested power above
all losses including the counts. The same proof
applies to (2) alone.

In the absence of an available path use the lifted
arrow count of Paths §2 with this $D_*$. The fixed
walk set includes all connectors and measured
arguments, and can cost a polynomial in $1+y$
times $1/a$ as there. Give every path first weight
$a^{5/2}$. A deleted vertex contributes exponent
at least $3/2$ and a cycle of length $l$ contributes
at least $5l/2-4$. In particular if $m>0$ the
exponent is at least
$$
                 m/2+\mathbf1_{\{m\ {\rm odd}\}} .                 \tag{5}
$$
Indeed an odd number requires a deletion or a
cycle of odd length, and $2l-4\ge2$ for $l\ge3$.
At $m=2$ the bound one can occur only on a two-cycle.
All remaining position factors are polynomial in
$1+y$. Use (5) with the differences between the
actual exponents and $5/2$, keeping any equalities
on sites until after charging the physical weights.
No physical site count was used to prove (5).

## 4. Physical and auxiliary incidences at fixed endpoints

We give the full-history bounds needed for the
configurations in (5). The number of specified
centered coordinates is bounded. They include
the endpoints supplying a slot in $\Phi$ and
the possible remaining slot of a bilinear.
All contractions into the output, or changes
of species there, cost the fixed finite component
bounds. A contact from an elementary path into
a physical row will be called a physical hit.
We distinguish these from auxiliary incidences.

**A separate estimate for a current on an auxiliary
slot.** Let $e_i$ denote any component of
$u_i^T C^{-1}B_s^T$, as in Paired §1. It is a
number at the given history, unrelated to the
equation substitution $e$ of §2. Enlarge the
output in Squares by complete lines for the fixed
coordinates, at strength one. Set
$\mathcal I(Y)=\mathcal Z^{-1}\int Y\,d\mu$.
For a single chiral current row $f$ and the
complete readings of Squares one has
$$
 \mathcal I(P(f))\le C_\epsilon M^\epsilon,\qquad
 \mathcal I(|e_i|^2 p)\le C_\epsilon M^{-2+\epsilon}.               \tag{6}
$$
The first is Variation §3. For the second expand
the complete lines of the fixed coordinates.
Each sublist is precisely the positive complete
pairs in Paired (2), with **only** the current
giving $e_i$ on the external lists. The remaining
lines are those of $B_s$. Their site colors may
be enlarged as there and all signs are unchanged.
Thus (6) uses no separation assumption on $f$
and the incident current. Apply Cauchy–Schwarz
and Squares (1)–(2):
$$
 \begin{aligned}
 \mathcal I(|e_i|\|T_f\|)
     &\le\{2\mathcal I(|e_i|^2p)\mathcal I(P(f))\}^{1/2}
                                             \le C_\epsilon a^{1-\epsilon},\\
 \mathcal I(|e_1 e_2|\,\|T\|)
     &\le\{\mathcal I(|e_1|^2p)\mathcal I(|e_2|^2p)\}^{1/2}
                                             \le C_\epsilon a^{2-\epsilon}.
 \end{aligned}                                                      \tag{7}
$$
In this display $T$ uses the enlarged output.
Selecting fixed slots is contractive. If the
other current has already supplied a physical hit,
use $\mathcal I(|e_i|\,p)$ and the same argument
with $\mathcal I(p)\le C_\epsilon M^\epsilon$.
This obtains a gain from each such auxiliary
incidence also on overlapping supports.

**No physical hit.** The terms with no auxiliary
incidence on a physical letter are grouped as
the full pair with its scalar and two-slot term.
Use Variation (2) at cost $a^{-1-\epsilon}$.
If at least one auxiliary incidence occurs on the
two singleton rows, apply (7). For an auxiliary
incidence on the two-label bilinear the site can
be anywhere. Its coefficient costs $a^{1-\epsilon}$
by Amplitudes (3). For $j=1,2$ such incidences,
the common site sum therefore gives power
$$
                 1+5j/2-4\ \in\ \{-1/2,2\}
$$
by Retained (7), including all remaining fixed
coordinates at cost $C_\epsilon a^{-\epsilon}$
by Paired (1). This calculation uses just one site
sum at $j=2$.

**At least one physical hit.** Write $j$ for their
number and $p$ for the number of these supplied
by equations. Then $1\le j\le2$ and $0\le p\le j$.
On a singleton row the physical site is fixed
by its incident path. This gives power $1/2$
per hit by Amplitudes (3), and a remaining row
uses Paired (1) or (7). A hit on the bilinear
fixes its site, supplying power one in total,
at least $j/2$. At $j=2$ impose both endpoints
equal on this term, retaining just the one
bilinear weight. Any other slot is a fixed
coordinate or an auxiliary incidence at that
site. A scalar has no physical hit. Thus relative
to (5) the net additional power is at least
$j/2-p$ using (4), before counting gains from
auxiliary factors.

## 5. The two exceptional pairs of endpoints

At $m=0$ use Auxiliary (1) with Graph (1).
This gives $(W_*H)\otimes\nu_{s,N}^{12}$ with
error at most $C a^{1/3}$, including the
auxiliary half forms and all the contacts on
the physical slots in that coefficient. For $m>0$
the cost in (5) is at least $3/2$ except when
$m=2$. By §4 we lose at worst one power. Thus
these other values contribute at most
$C_\epsilon a^{1/2-\epsilon}$.

At $m=2$, a deletion also gives spare power.
For a two-cycle the lower bound one from (5)
can be used up exactly in two ways.

1. With no physical hit, a full unsubdivided
   physical coefficient at cost $a^{-1-\epsilon}$
   remains, and both paths are ordinary slots
   in $\Phi$. Indeed an auxiliary half or cross
   form gains one power, and either of the
   last two lines of (4) gains at least $3/2$
   relative to $5/2$. Any incidence on a physical
   letter by an auxiliary slot leaves a loss at
   most $1/2$ by §4.
2. With physical hits, $j/2-p=-1$ requires
   $j=p=2$. These terms are exactly (2), including
   the two possible slots on the **same** bilinear.
   There is no remaining physical factor.
   Again an extra auxiliary half or cross form
   would leave a strict positive power.

Every other term here gains at least $1/2$ before
the arbitrary losses. In case 2 we can take the
entire (2), including the available configurations
and deletions since their costs are already bounded
as above. We have also proved
$$
              \|\mathcal R_{s,N}\|_{\rm TV}
                             \le C_\epsilon a^{-\epsilon}           \tag{8}
$$
on each coefficient.

For case 1 use Source §§3–4 on the single grid
of width $u_0$. The two paths have the physical
factor $a^5$, or $u_0^5$ times the $b^{-5}$ of
that proof at $b=u_0/a$. We spell out why its
reduction works here. On the two-cycle the sites
are within $20D_*$ in the ordinary lifted cube.
When the cells differ, a boundary strip gives
at most $C a^{-3}(1+y)^C$ ordered choices.
When either endpoint is within $100D_*$ of
the prescribed walks or corners the count is
at most $C a^{-1}(1+y)^C$. With the power five
and Variation (2) both exceptions have error
at most $C_\epsilon a^{1-\epsilon}$. In the
same cell outside those exceptions a suffix
of length at least $D_*$ has an unshared
stretch with zero adjoint Haar mean, by the
tree property. If both are shorter, use the
last $D_*$ steps of the common prefix with
the adjoint second moment Source (6), keeping
one variable on both appearances. It leaves
the color metric at the root and the signed
suffix contraction in Source (4). As in that
proof one can first retain **all** ordered
pairs at distance at most $20D_*$ in the cell,
since every discarded configuration outside a
two-cycle costs at most the deletion or available
bound. Restore the omitted near-walk pairs
with their stated error.

All these operations apply unchanged to the
centered output at $s$. The full estimate in
Variation (2) is on that output, the supplementary
coordinates are prescribed in front of it, and
the passage of Source §2 holds on the entire
retained vector. The singlet contraction allows
Graph §3 on the new shorter paths as a single
additional window per ordered pair. Its expansion
and uniform polynomial size follow by adjoining
the two endpoints and the two suffixes of total
length less than $2D_*$. Connections to the larger
cells are bounded functions of $W$ only and can
be restored after this step. Consequently case 1
on $(W,A)$ is controlled by Passage (1), times a
fixed constant, plus $C_\epsilon a^{1-\epsilon}$.
This is where variation **after** retaining the
gauge arguments, as opposed to an estimate with
arbitrary multipliers on the fine gauge field,
is needed.

Finally restore the two set-aside factors.
The elementary polynomial $\widehat Z$ has
bounded coefficients by Block (3). The
exponential of the ordinary fine pair differs
from one by $O(a)$ on each coefficient. This
uses the fixed dimension, including simultaneous
noisy and noiseless requests. By (8) and the
bounds just proved it changes the result by
at most $C_\epsilon a^{1-\epsilon}$. The
other errors with a positive power of $a$
are bounded by the right side of (1) after
decreasing $c$. This proves (1).

On proper physical sublists the corresponding
estimate with no $\mathcal R_{s,N}$ follows
from Block (1). Recover any lower fixed auxiliary
levels by the bounded actual substitutions of
Auxiliary §4. On words without the new term,
Sewing (2) with the level of Joint §2 and
Auxiliary §5 gives the common limit on the fixed
measured graph. The comparison is in total
variation, hence includes bounded joint Borel
tests. Derivatives of bounded gauge tilts of
Graph §4 at fixed orders preserve these bounds.
For local tests the order of limits is the one
in Volume.

The critical count for (2) was
$2(3/2)+1-4=0$. Dropping the two-equation
term by the separated-current argument would
use a separation hypothesis that is absent
here. We have made no such deletion and have
not determined its limit in (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
