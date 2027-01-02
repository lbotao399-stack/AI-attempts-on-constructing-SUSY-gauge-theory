# The unnormalized connected numerator on the rough image

## Two copies and one change of labels

At width three the auxiliary diagonal in [exterior](exterior.md)
is zero. At fixed $B$ write $\rho_I$ for the actual coefficient
of the ordered terminal slots $I$ before integrating them,
with the other tags zero. The scalar integrand is
$G_\beta\,3^{-n_3/2}\operatorname{Pf}(CL_3)$ times the conditional
Haar measure. Call that positive measure $d\mu$ and let $A$
be the terminal skew matrix from the [lift](lift.md).
Thus $\rho_0=\int d\mu$, $\rho_{ij}=\int A_{ij}\,d\mu$ and

$$
 \rho_{ijkl}=\int(A_{ij}A_{kl}-A_{ik}A_{jl}+A_{il}A_{jk})\,d\mu .
$$

After full terminal integration the unmarked law instead
uses the original physical Pfaffian, by the unit noise
integral. No estimate here replaces one of these measures
by the other.

Let $A^0$ be the reference evaluation on $U^0$ of the same
extended terms and write $D=A-A^0$ in this calculation.
For one pairing the exact numerator is

$$
 \begin{aligned}
 &\rho_0\int A_{ij} A_{kl}\,d\mu-\rho_{ij}\rho_{kl}\\
 &\quad=\tfrac12\int
  (D_{ij}^{(1)}-D_{ij}^{(2)})(D_{kl}^{(1)}-D_{kl}^{(2)})
                                        \,d\mu^{(1)}d\mu^{(2)} .
 \end{aligned}
$$

Use the [full expansion](compact.md) twice. Each difference
of a matrix term from its value at $U^0$ can be estimated
by integrating one left derivative on the path of hard
displacements. After enlargement attach to it the local
variables and flag tests read by that displacement.
In a small neighborhood the price has a factor $C_Jg(1+R)$.
If a large variable occurs, use
$C_Jg(1+R+\|\phi\|)$ on the selected union. Only two
distinguished insertions occur. The extra two powers
of Gaussian length have a bounded integral by reserving
a further eighth of the negative exponent in compact.
For the long series use the original derivative sum and
a power of the support size to locate the variable,
paid by half the unused support exponent. All of this
holds on the extended arrays because the path uses
actual unitary exponentials. Each insertion therefore
has a rooted sum at most $C_J g$ in a positive exponent,
over both endpoints and all spin-color entries.

Merge by intersection of the enlarged supports in **both**
copies, joining also supports of the insertions. The two
families within each copy must satisfy the original tests.
A marked connected component with just the first insertion
can be exchanged between copies. Its compatibility is
unchanged because all tests with the remainder are disjoint,
including tests for omitted positive pieces, absent face
cutoffs, integration variables and flagged neighborhoods.
At each unselected reference location the product uses
the same multiplicity before and after this exchange.
The exchanged integral therefore has equal magnitude
and opposite sign from that insertion. This is an
involution, also at zero values of an unselected cutoff.
All surviving terms join the two marks.

## Rooted bounds and the divisor

Let $\mathcal N(B)$ be the scalar in the first display
of [the compact estimate](compact.md) with the permanent
cutoffs and the first half of the permanent output
exponential included. It excludes all optional factors
and positive squares admitting omissions. These have
modulus at most one when unselected. If the permanent
cut vanishes all the corresponding numerators vanish.
Write $\mathrm{MST}$ for minimum tree length on the cell
positions in lattice graph distance. With smaller fixed
exponent $s'>0$ and a finite constant $C_J$,

$$
 \begin{aligned}
 \sup_i\sum_{\substack{j,k,l\\\mathrm{sites,\ spin,\ color}}}
 e^{s'\mathrm{MST}(i,j,k,l)}
 \left|\rho_0\rho_{ijkl}
       -\rho_{ij}\rho_{kl}+\rho_{ik}\rho_{jl}-\rho_{il}\rho_{jk}\right|
 \le C_J g^2\mathcal N(B)^2 e^{2u_*N}.
 \end{aligned}
$$

Indeed double the unmarked primitive bounds of compact.
The strict margin $2(u_*/4)<u_*$ leaves room at
radius $\varepsilon/g$ for each of two square-zero
insertion variables, with $\varepsilon$ chosen after $J$.
Apply the first tree sum there to a merged component
through $i$. Its traversal pays the tree length at
$s'\le s/2$. Other components are bounded by the exponential
of their total unmarked weight by dropping disjointness,
at most $e^{2u_*N}$. Take the coefficient of both
insertions, giving $g^2/\varepsilon^2$. There are three
pairings, with the indicated signs. The conclusion is
for their full antisymmetrization. For the raw fourth
term alone the two unconnected insertions are allowed.
At fixed $i$ the partner sum with pair-distance weight
is bounded by $C_J$ and the other pair sum by $C_J N$,
times $\mathcal N(B)e^{u_*N}$. This follows by the
same rooted estimate for the $D$ terms and the ordinary
row sum for $A^0$. A one-tree bound on disconnected
products would fail even for a constant Gaussian.

On the good output domain all unflagged reference squares
factor out and the scalar logarithm exists. Insert the
two tagged differences in a **single** integral with
factors $(1+t_1D_{ij})(1+t_2D_{kl})$, $t_1^2=t_2^2=0$.
The logarithm selects the covariance by multiplication
of these polynomials. The second tree sum at the same
tag radii gives

$$
 \sup_i\sum_{\substack{j,k,l\\\mathrm{sites,\ spin,\ color}}}
 e^{s'\mathrm{MST}(i,j,k,l)}
 |[\chi_i\chi_j\chi_k\chi_l]\log\rho|\le C_Jg^2 .
$$

The change from the raw coefficient to the logarithm
is precisely subtraction of the three products of
quadratic means, as in [the direct calculation](integration.md).
These are current-cell estimates uniform in period.
No division by $\rho_0$ is used on the rough image.
For $SU(3)$ the sum has all 32 entries at each site
at each end, so contracting two of the four colors
against either the symmetric cubic or the bracket uses
the literal finite tensor norm. No simplification based
on the number of quadratic invariant tensors has been
made. For a finite group the exterior degree is absent.
