# Independent review of the curvature-weighted complement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2 and E08.2, 28 December 2026 UTC.

**Accept [Complement (1)–(4)](overlap_ward_contact_measure_dec28.md)**
under its cited hypotheses, proof blob
**cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b**.
I checked all 18 local pins against
**69a9c3eab7700f10493b1e5977ad4121e30aac9e**
and the November PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
In particular I used
[Complete](overlap_division_retained_dec24.md)
**59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**,
[CPaths](overlap_local_ward_curvature_paths_dec28.md)
**151334623f3acf48507d995828297f12dbb144bb**,
[CPairs](overlap_local_ward_curvature_pairs_dec28.md)
**d822a111342b8fb3abadd5dc4c1e28337bb57624** and
[Contacts](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6**.

Keep the selected massless four-axis antiperiodic adjoint
Majorana law, its centered output at fixed level $t$, fixed
physical period $d$, positive exponent, original orientation,
all ranks and single vacuum normalization. Use the fixed
degrees, paths, spin lifts and profile budgets of Table and
Schedule. For $Y$ use fixed positive cells, bounded
deterministic profiles and the original six runs of CPaths (1).
No quadrature limit of these profiles is used.

## The positive evaluation

In [the linear evaluation (1)–(2)](overlap_division_variation_dec24.md)
**f6e9d24b8419e44b639dad8bb11cff2326f6cebb**,
the complete output lines have signs $+1,-1$ in the two
chiralities. In the notation of
[the occupied words (1)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
the plus pair is $a_2^\dagger(-a_1^\dagger)$
and the minus pair removes a filled line with sign minus.
This gives precisely the source signs in Square (1).
An ordered external pair also carries its own chiral sign.
Whole pairs commute. An output line may occur on both
sides of Complete (1). At the empty list its identity gives
$\|T\|^2=P_t(\varnothing)^2$ with nonnegative right root.

For each site and chirality the complete-line row is the
exterior exponential of the signed spin pair contracted
with the color metric. The orthogonality of each real
adjoint matrix preserves that metric. All $6V_t$ lines,
where $V_t$ counts sites at $t$, have coefficient of
modulus one in each of their two choices. Therefore
$$
       \|\xi_t\|^2=2^{6V_t}.
$$
The row is invariant for Networks §1, with no observed
history. Conjugation followed by the spin partner preserves
the square budgets and the positions of the transports.

Use CPaths (2) with no microscopic insertion on the
$2|A|$ centered ordinary slots of Complete (1). The
complete-line evaluation supplies no scalar contraction
of these slots. The endpoint rotations thus apply before
taking absolute values. In (3)–(4) of CPaths a fermionic
path gains at least $1/4$ in powers of the fine spacing $a$,
including a two-cycle with a clover and a ray. A nonempty
local list gains at least $4/5$ before small losses by
LocalRead (1). With fixed $t,d$ this leaves $1/20$
after the fixed polynomial factors. Repetitions in
$|Y|^{2k}$ for integer $k\ge0$ use the same gauge paths.
For $A=\varnothing$ the reciprocal clover pairs give
the shared connector and color divisor three in CPairs.
Local (3) costs $a^{5/4}$ in the $L^2(|\rho_t|)$ norm of each
averaged difference. The remaining polynomial envelopes,
bounded means and Retained (1) give the first case of (2).

## Mixed estimates

For nonempty $I$ at least one of $A,I\setminus A$ is
nonempty. Apply Complete (2) first with one and then
with $|Y|^2$. Each square root costs at most
$C_{I,t,d}a^{1/40}$. Cauchy–Schwarz with the measure
weighted by $\|T_{I,t}\|$ gives (3). The multiplier
may be any bounded scalar on the whole history only
after taking this absolute bound.

For the single equation incidence use Contacts §2 on
the full exterior product. Interpolating its unweighted
power $4/5$ with the $|Y|^2$ power $-\delta$ gives
$2/5-\delta/2$. For $b\ge1$ elementary labels and
$\delta=1/(1000(b+2))$ the three worst powers obey
$$
 \min\left\{\frac1{40}-b\delta,\,
 1-(b+1)\delta,\,
 \frac25-\frac\delta2-(b-1)\delta\right\}
 >\frac1{40}-\frac1{1000}>\frac1{100}.
$$
For the empty list only the output two-form needs the
error bound. The leading scalar term uses (2) with
$k=1$ and Table (1) with exponent $2r$ for each of
$r\ge1$ entries. Thus both inequalities hold before
the final Borel tests. Fixed-width Borel rows use the
absolute coordinate expansion of Schedule §5. The
deterministic square budgets allow any number of
tree widths. The operator cost of Products (12) is
fixed at $t,d$.

I independently checked Complete (1) on 240 exterior
examples in Gaussian integer arithmetic, using paired
wedges before a common normalization, two input lines
per chirality and one output line per chirality. Of
these, 180 had zero vacuum overlap. All 5952 signed
pair coefficients tested were nonnegative. In 27 cases
$P_t(\varnothing)=0$ while some $P_t(A)>0$.
These finite checks test signs and rank defects.
There is no estimate uniform in arbitrary growing
$t$ here or limit for an arbitrary history multiplier.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
