# Finite angular matrices for the full bare local Ward insertion

Take the Wilson–Majorana theory of [the original Ward identity (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md), with $N^4$, $|m|\le1/2592$, and $g^2=K_0/\log N$ for fixed $K_0>0$. Use the original normalization of every gauge link, Majorana row and global ghost polarization. For a fixed finite product of local gauge-invariant polynomials in link matrix entries and ordered gluino rows, write $O$ for the entire product. Each local factor has fixed degree, coefficient bounds and support radius; the centers may move with $N$. The time trace is ordinary, with the original antiperiodic seam. The statements below apply for $N$ larger than twice the temporal extent of each local factor. They include coincident insertions with their original order.

For any $D>0$ there is $A_D$ such that retaining doubled electric labels $l\le L=\lceil A_D\beta\rceil$ on every spatial bond approximates the normalized correlator of $O$ to absolute error $C_D N^{-D}$. The same assertion holds **term by term** for the original current, probe variation and full local breaking term in (21):
$$
 -\sum_{\substack{x,\mu\\\mathrm{sites,\ directions}}}
   (\partial_\mu^c\xi_x)^T C\langle S_\mu(x)O\rangle,
 \qquad g\langle Q_\xi O\rangle,
 \qquad \sum_{\substack{x\\\mathrm{sites}}}
    \xi_x^TC\langle B(x)O\rangle .
 \tag{35}
$$
Here $\xi$ is any one of the four commuting ghost polarizations with an assigned lattice profile, $C$ is the source charge-conjugation matrix, $S_\mu$ the bare current and $B$ the precise defect in (19). Polynomially bounded sums of translated local words, coefficient norms and engineering powers of the inverse spacing are allowed by enlarging $A_D$. In particular the gluino mass, Wilson operator, three-gluino term, all curvatures and the contact $Q_\xi O$ are present. The spin structure in (21) requires the continued profile and its seam contribution.

**Temporal link matrices.** Expand each monomial as a finite tensor contraction; a temporal link contributes a representation matrix or its dual. Across any given slab collect these matrices into static representation factors at their spatial sites. At that slab the group integration is precisely the invariant projection on the kinematic gauge–Fock space tensored with these factors:
$$
 \int \mathcal U(h)\otimes R(h)\,dh=P_{\rm G,R}.
$$
Here $h$ is the collection of temporal links, $dh$ product Haar probability, $\mathcal U$ the site gauge action, and $R$ their tensor product on the open color indices, with the dual wherever the path is reversed. The temporal gauge change that gives the unmarked heat kernel commutes with the spatial gauge action. Leaving the displayed matrix factors in this same change of variables gives the kinetic convolution tensored with the identity, restricted to this invariant space. Equivalently one first takes temporal gauge on a strip: the temporal matrices transmit their indices along the strip, and Haar integration intertwines the two ends. This is the [charged-bond Gauss projection](tube_review.md) with each temporal representation retained only where it occurs. The coherent gluino temporal kernel transforms by the ordinary site action in exactly this integral. Its fermion boundary sign survives the change of variables. [Original coherent transfer and its normalization](../stage35_followup_20261124/sources/wilson_source_compatibility.md#2-canonical-variables-hopping-variables-and-the-physical-trace)

At any fixed cut the number of open legs and their spins are bounded by the degrees. For each local word separately the number of half-integer legs across the cut is even. Indeed apply the central gauge transformation $-1$ on all vertices of the portion of the word to one side of the cut. Its gluinos are adjoint and its spatial links on that side have both endpoints there. The only minus signs left are the half-integer matrix factors crossing the cut. A second cut outside this word exists at the stated periods. Gauge invariance then gives the required parity. Reducible factors may be decomposed into irreducibles; the central parity is unchanged in each summand. Odd-site parities for each word can therefore be joined by paths inside a spatial neighborhood of bounded size. Different words may be arbitrarily far apart. Their paths need never join.

**Bounds in the charged spaces.** Write $T_R$ for the unmarked kinetic-centered transfer restricted to the invariant space with static tensor factors $R$. On each irreducible site sector the [charged-sector comparison](ward_sectors_review.md) gives, for all integer $M\ge3$,
$$
 e^{-C_O\beta}\|T\|_M\le \|T_R\|_M\le e^{C_O\beta}\|T\|_M.
 \tag{36}
$$
A fixed direct sum or tensor product changes the upper bound only by a constant. To verify (36), include the short parity paths and every neighbor of their endpoint tiles in the detached box. In either source sector the interior Fock and static spins have bounded sum. Thus (24) holds in that sector relative to its own partition, and with probability at least $1/2$ the energy of the bounded seed box is at most $C_O\beta$. Replicate this low event, then compare in each common exterior block before adjoining static factors. Toggle the doubled parities on the mod-two union of paths; this changes the odd parities exactly at the required sites. The three comparable intra-tile spins of (25), with heights enlarged by the bounded total site spin, give at least one target singlet. The replacement costs $C_O\beta$ on the low event. The event has at most $e^{C_O\beta}$ label assignments and the source multiplicity obeys the same bound. Reversing the two sectors proves (36). The tail proof in each sector retains the repeated estimate (29) by the same interior spin bound. For $P_R$ the cutoff projection and $L$ larger than a fixed multiple of $\beta$, it gives
$$
 \|(1-P_R)T_R^{1/2}\|_{2N}^2
   \le C_O N^3 e^{-c_O u_{L+1}}\|T_R\|_N .
 \tag{37}
$$
The power $N^3$ counts spatial bonds. Both estimates hold for $R$ trivial; only the finitely many slabs carrying explicit temporal matrices incur the cost in (36).

**The exact joint row and compression.** At a spatial slice multiply the spatial link entries and take the full coherent Berezin insertion of the Grassmann polynomial there, including all signs from its original order. As a map between adjacent finite color spaces, its matrix relative to the unmarked density $B=vF$ is denoted by $H$. The [canonical row estimate (8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) gives $\|H\|\le C_O$ pointwise: link matrices have norm one, there are finitely many entries, and all rows at the slice are combined before taking the relative matrix $F^{-1/2}F[O]F^{-1/2}$. The map intertwines the site actions. On each static sector let $B^{1/2}K^{1/2}=U_R T_R^{1/2}$ denote polar decomposition after tensoring with the static identity. Between successive cut sectors $R,R'$ the original source step therefore is
$$
 W_{R,R'}=T_R^{1/2}U_R^\dagger H U_{R'}T_{R'}^{1/2}.
$$
Its literal compressed matrix is $P_R W_{R,R'}P_{R'}$. In particular its entries are those of $K^{1/2} B[O] K^{1/2}$ between the retained invariant vectors, with the static indices contracted as above. Each retained bond has dimension $\sum_{\substack{0\le l\le L\\\mathrm{spins}\ l/2}}(l+1)^2$ before the Gauss projection. The spatial Haar matrix entry calculation in [§7](README.md#7-norm-resolvent-approximation-to-the-physical-hamiltonian) applies entrywise with the additional fixed polynomial factors.

Schatten Hölder bounds $\|W_{R,R'}\|_N$ by $C_O\|T_R\|_N^{1/2}\|T_{R'}\|_N^{1/2}$. To bound its compression error, insert $1-P_R$ on the left or $1-P_{R'}$ on the right and use (37). This gains at least one factor $C_O N^{3/2}e^{-c_O u_{L+1}/2}$. The $N$ maps in the cyclic product may be rectangular; ordinary Schatten Hölder applies by placing all spaces in a direct sum. Telescoping the trace and dividing by $Z=\|T\|_N^N$ costs at most
$$
 C_O N^{5/2}\exp[C_O\beta-c_O u_{L+1}/2].
 \tag{38}
$$
Here the number of charged slabs is bounded by the total temporal extent of the input words, regardless of their relative separations. Unmarked trivial-sector steps cost exactly $\|T\|_N$ each. Spinor profiles, original factors of $g$ or $1/g$, and polynomially many translations multiply (38) by at most a fixed power of $N$. The same telescoping bound with trivial sectors controls the compressed partition. The absolute value of the full normalized numerator is at most $C_O e^{C_O\beta}$ before any extra polynomial prefactors. Consequently dividing by the compressed partition preserves the prescribed error upon enlarging the cutoff constant. Since $u_{\lceil A\beta\rceil}\ge c A\beta\log A$ for sufficiently large fixed $A$ and $\beta=4\log N/K_0$, (38) proves (35).

In particular one can retain every bare local term of the ghost-linear identity in a common finite angular calculation at each regulator, including contacts on coincident temporal supports. The identity allows a nonzero $\langle B(x)O\rangle$. Establishing cancellation after mass and current renormalization, together with convergence across spacings and closure of the quantum supersymmetry algebra, remains necessary.

[Independent Ward and source audit](ward_compression_review.md) · [Independent charged-sector proof](ward_sectors_review.md) · [Finite replay](verify_static.py)

## Two global ghost polarizations

Let $Q_\xi,Q_\zeta$ be the two original odd variations (15) for commuting spinors, and $S_{\rm total}$ the full action in (20). Apply the original divergence-free Ward formula first to $Q_\zeta O$, and next with $Q_\zeta$ to the product $(Q_\xi S_{\rm total})O$. Its first factor is odd. This gives
$$
 \langle Q_\xi Q_\zeta O\rangle
 =\langle(Q_\xi S_{\rm total})Q_\zeta O\rangle
 =\langle(Q_\zeta Q_\xi S_{\rm total})O\rangle
  -\langle(Q_\zeta S_{\rm total})(Q_\xi S_{\rm total})O\rangle .
 \tag{39}
$$
Interchange $\xi,\zeta$ and add. The products of odd action variations cancel before integration, including coincident sites in their original Grassmann order. With $\{Q_\xi,Q_\zeta\}=Q_\xi Q_\zeta+Q_\zeta Q_\xi$,
$$
 \langle \{Q_\xi,Q_\zeta\}O\rangle
 =\langle (\{Q_\xi,Q_\zeta\}S_{\rm total})O\rangle .
$$
Both sides of the ordered and symmetrized identities are covered by (38): each additional variation differentiates the original transporter or field on a bounded stencil, and the product of two action variations is a sum of at most a fixed multiple of $N^8$ local products. This controls all ten symmetric spinor-component pairs of the original ghost-quadratic test. Identification with the translation generator on renormalized sources requires a separate dynamical estimate. [Independent graded-sign audit](two_ghost_review.md)

There is a finite obstruction to one proposed identification of (39). On a period-four spatial direction choose the commuting link background of the [explicit translation test](two_ghost_review.md). The four successive fundamental plaquette half-traces in that direction equal $1,0,0,1$. At the first plaquette its holonomy is the identity, where every group tangent has trace zero. Hence the even derivation $\{Q_\xi,Q_\zeta\}$ annihilates its half-trace there, whereas its central lattice difference is $(0-1)/2=-1/2$. This excludes naive off-shell central-difference closure on all composite observables at finite spacing. The two-ghost continuum identity still requires renormalization and a limit.
