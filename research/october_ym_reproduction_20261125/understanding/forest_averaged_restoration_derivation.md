# October Yang–Mills: the actual forest-averaged physical density

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, root.
Date: 25 November 2026. Task: october-pure-reproduction, issue 112.

Source: the 28 October OpenAI submission, original commit
3456e5e75cf8d4cd558955a5c7638fba2d68f464, identical reviewed files at committee
commit b379615f559643d30b49fb2e05e1efb83d755fc8.

This calculation follows the active physical route through Greenbelt,
Garden, Sprung, Toll, Catkin, Aurora, Syllabus, and Song. It supplies the
pointwise density calculation left outside the preceding generic
forced-scalar restoration. Every named quantity below is source notation;
its meaning is given where it enters. Source-body inspection and the
separate unmodified compiler replay have different statuses.

## 1. The full quantity to be reproduced

In the source, G is the compact gauge group, c and f the coarse and fine
periods, S the blocking StepData, T the corresponding Tube, R the incoming
representation, and V an arbitrary complete coarse gauge configuration.
The normalized product Haar measure on fine configurations is prior G f.
The blocking density is S.density. The exact target is

\[
 S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 =
 \int
 S.\operatorname{density}\ R.\beta\ U\ V\,
 R.\operatorname{eval}(U)\,d(\operatorname{prior}Gf)(U).
\]

The incoming representation contains its scalar R.v, full path action,
regular activities, and forced gas:

\[
\begin{aligned}
R.\operatorname{eval}(U)
={}&\exp\!\left(
 R.v\,\#\operatorname{Site}f
 -R.\operatorname{path.inChannels}(R.\operatorname{clip},R.p,R.\beta,U)
 -R.\operatorname{activities.additive}(R.p,U)
 \right)\\
&\quad{}\times R.\operatorname{activities.gas}(R.p,U).
\end{aligned}
\]

The symbol \(\#\) means the cardinality of the finite set or finite type
that immediately follows it. No normalization by the final partition
function occurs in this identity.

The source H : Cash contains the actual intake, local integration,
summability and uniform activity estimates for these data. Its parameters
W, α, μ, L, Q, o and C retain their source meanings: the supplied numerical
bounds, scale and chart data, finite scale, target estimates, prescribed
order, and intake parameter. χ is the source cutoff choice. The analytical
production of every Cash field is not inferred from the existence of this
structure. The exact use of those fields is traced below.

Source:
[RG/Block](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean),
[RG/History](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean),
[Batch](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Batch.lean).

## 2. Forest changes preserve the entire scalar

Here F and H denote two forests for the same S.ratio; in this section H
is a forest, not the Cash above. A forest selects trunk bonds and provides
a path from every fine site to its coarse root.

### 2.1 The full change of coordinates

JacF identifies the nonroot sites with trunk bonds by sending a site i to
the used oriented edge of F.up i. Opposite orientations cannot make this
map noninjective: they would require the forest height to decrease in
both directions. The resulting source bijection tallyF F H matches all
trunks of F with all trunks of H. Consequently

\[
 \#F.\operatorname{trunks}=\#H.\operatorname{trunks},
 \qquad
 \#F.\operatorname{Free}=\#H.\operatorname{Free}.
\]

For a full Lie-algebra-valued bond field v, the source aligns takes the
sum along the complete forest path. The source gradient takes the
difference at the ends of a bond. The source bundled field is

\[
 \operatorname{bundled}F\,v
 =
 v+\operatorname{gradient}(\operatorname{aligns}F\,v).
\]

Path telescoping proves its trunk values vanish. It also proves that it
fixes a field already vanishing on F.trunks, and that the correction
annihilates a gradient whose site field vanishes at every coarse root.

The full source map surgery F H t, with t the trunk bijection, has two
branches. At an H trunk it copies the original F trunk entry through
\(t^{-1}\). Off H trunks it is literally bundled H (directF F v): directF F supplies
zero at F trunks and the original entries off F trunks. The separate
copied branch retains every original F trunk entry. The source inverse identities are

\[
\begin{aligned}
 \operatorname{surgery}H\,F\,t^{-1}
   \bigl(\operatorname{surgery}F\,H\,t\,v\bigr)&=v,\\
 \operatorname{surgery}F\,H\,t
   \bigl(\operatorname{surgery}H\,F\,t^{-1}\,v\bigr)&=v .
\end{aligned}
\]

These are identities on the entire bond and color carrier.

The source scaleMatrix represents this linear map, first over the
integers and then over the reals. The integer matrix and its inverse are
both integer matrices. Taking determinants in their inverse identity
gives an integer unit; therefore

\[
 \left|\det\bigl(\operatorname{scaleMatrix}F\,H\,t\,\mathbb Z\,G\bigr)\right|=1,
 \qquad
 \left|\det\bigl(\operatorname{scaleMatrix}F\,H\,t\,\mathbb R\,G\bigr)\right|=1.
\]

This is an exact finite-dimensional determinant identity for the full
field.

### 2.2 Congruence of the vacuum quadratic forms

Now X and Y are the source Coats built with F and H, with the same scale
parameter and the source premise P.Funds S T. In the actual Greenbelt
application, H.laws.intake.ready supplies this premise. A Coat records the forest, scale, width, field, and local
packet data. Its blank form uses unit background and empty seed data.

Silhouette uses its literal local name A for the full real scaleMatrix.
Its two identities are

\[
 Y.\operatorname{blank.form}(A v)=X.\operatorname{blank.form}(v),
 \qquad
 A^{\mathsf T}\,Y.\operatorname{blank.sleepy}\,A
   =X.\operatorname{blank.sleepy}.
\]

The first follows because the full oriented rows annihilate the
zero-root gradient. The second follows by the trunk-coordinate
bijection. Adding the two complete quadratic forms gives

\[
 X.\operatorname{blank.plate}
 =
 A^{\mathsf T}\,Y.\operatorname{blank.plate}\,A.
\]

Hence

\[
\begin{aligned}
 \det(X.\operatorname{blank.plate})
 &=
 \det(A^{\mathsf T})\,
 \det(Y.\operatorname{blank.plate})\,\det(A)\\
 &=
 (\det A)^2\det(Y.\operatorname{blank.plate})\\
 &=
 \det(Y.\operatorname{blank.plate}).
\end{aligned}
\]

The companion neutral identity shows that for a fixed forest the blank
plate is independent of the remaining Coat data.

### 2.3 All scalar factors

The source measure_g is the one-free-bond chart and Gaussian factor;
Ñ is the source ChartRatio, β the positive coupling, and G.ColorIndex
the full color index type. Its exact formula is

\[
 \operatorname{measure\_g}(\text{Ñ},\beta)
 =
 \text{Ñ}.\operatorname{scale}
 \left(\sqrt{2\pi}\,\operatorname{gStep}\beta\right)^{\#G.\operatorname{ColorIndex}},
 \qquad
 \operatorname{gStep}\beta=(\sqrt\beta)^{-1}.
\]

The source deducted scalar is

\[
 X.\operatorname{deducted}(\text{Ñ},\beta)
 =
 \operatorname{measure\_g}(\text{Ñ},\beta)^{\#F.\operatorname{Free}}
 \exp\!\left(-\frac12\log\det(X.\operatorname{blank.plate})\right).
\]

The source prefactor comes from the normalized blocking penalty:

\[
 \operatorname{prefactor}(S,G,\beta)
 =
 \bigl(S.\operatorname{penaltyZ}(\beta,G)\bigr)^{-\#\operatorname{Bond}c}.
\]

The source levy and overhead include the incoming vacuum density and
the complete baseline action, whose exponential is Raw.stone:

\[
\begin{aligned}
 \operatorname{levy}(X,R)
 &=
 \operatorname{prefactor}(S,G,R.\beta)\,
 e^{R.v\,\#\operatorname{Site}f}\,
 \operatorname{Raw.stone}(T,R.\beta,X.x,X.V),\\
 \operatorname{overhead}(X,R,\text{Ñ})
 &=
 \operatorname{levy}(X,R)\,
 X.\operatorname{deducted}(\text{Ñ},R.\beta).
\end{aligned}
\]

Equal free-bond cardinalities and equal full determinants give equal
deducted scalars. With the same scale and external field, levy is also
equal. Thus overhead is independent of the chosen forest. Its
positivity comes from the supplied positive coupling, chart density,
blocking normalization, and positive vacuum matrix. No positivity of
the final forced gas is needed.

Sources:
[JacF](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/JacF.lean),
[Unimod](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Unimod.lean),
[Silhouette](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Silhouette.lean),
[Fact](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fact.lean).

## 3. The forest variables really are independent

Greenbelt uses the source finite type

\[
 \operatorname{Reserve}S
 =
 \operatorname{Site}c\longrightarrow
 \operatorname{Forest}(S.\operatorname{ratio}).
\]

A reserve chooses a forest independently at every coarse site. The
global forest allot r uses the up-edge and height of r at the parent
coarse site of each fine site. The forest step preserves that parent;
therefore its strict height decrease comes from the same selected
forest at both ends. This establishes that allot r is a valid forest.

The forest type is finite: the source injects it into its up-edge and
bounded-height data. Heights are at most
\(4S.\operatorname{ratio.count.val}\), and are therefore encoded in
\(\operatorname{Fin}(4S.\operatorname{ratio.count.val}+1)\).
It is nonempty by Tree.select and the supplied odd-side hypothesis.
The source likely is the normalized finite sum:

\[
 \operatorname{likely}(f)
 =
 \frac{1}{\#\operatorname{domain}(f)}
 \sum_i f(i).
\]

Threads.choice_kernel proves the independence identity by splitting a
choice function into its values on a finite subset X and on its
complement. In that proof, A and B are the two finite function types,
and F and G are functions of those two separate restrictions. Its
complete finite-sum calculation is

\[
\begin{aligned}
 \frac{1}{\#A\,\#B}\sum_{i:A}\sum_{j:B}F(i)G(j)
 &=
 \frac{\left(\sum_{i:A}F(i)\right)
       \left(\sum_{j:B}G(j)\right)}{\#A\,\#B}\\
 &=
 \left(\frac{1}{\#A}\sum_{i:A}F(i)\right)
 \left(\frac{1}{\#B}\sum_{j:B}G(j)\right).
\end{aligned}
\]

The denominators are nonzero because the forest choices are nonempty.
Induction in jurisdictions gives the corresponding product identity
for any finite family whose complete dependency sets are disjoint.
Those dependency sets must first be proved from the integrated
activities.

Sources:
[Threads](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Threads.lean),
[Greenbelt](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Greenbelt.lean).

## 4. Why a full integrated activity has local forest dependence

Garden.Travels compares two Coats X and Y at the same α, width o.K,
coarse field V, and χ. Their forests agree on all up-edges whose
coarse parents lie in the complete ground of the molecule s. The
source ground includes every component of that molecule, at the
specified radius and Q.halo.

The proof has two different integrations.

First, paths brings both slice integrals back to the same full fine
Haar probability space through their measure-preserving bridge maps.
Sway and foreclose establish the matching trunk membership and full
draped fields in the needed region. H.integrated supplies the absolute
integrability needed for this change of variables and Fubini.

Second, the Gaussian laws may differ outside that region. The source
local name I is the complete podium region determined by H.unionP s.
Crop supplies equality of the covariances restricted to this whole
region:

\[
 \operatorname{circuit}I\,X.\operatorname{relating}
 =
 \operatorname{circuit}I\,Y.\operatorname{relating}.
\]

For each fixed full Haar input u, the source local functions g and y
are the two complete integrands after wrapping with their respective
bridge values. Clump.complete gives

\[
 \operatorname{swim}I\,p=\operatorname{swim}I\,q
 \quad\Longrightarrow\quad
 g(p)=y(q).
\]

Here swim retains the coordinates in the specified region, spill is
its right inverse, and arch is the Gaussian marginal on that region.
Pond.orbit then gives the exact calculation

\[
\begin{aligned}
 \int g(z)\,dX.\operatorname{dice}(z)
 &=
 \int g(\operatorname{spill}I\,i)\,
    d\operatorname{arch}(I,X.\operatorname{relating})(i)\\
 &=
 \int y(\operatorname{spill}I\,i)\,
    d\operatorname{arch}(I,Y.\operatorname{relating})(i)\\
 &=
 \int y(z)\,dY.\operatorname{dice}(z).
\end{aligned}
\]

This is equality of the relevant complete marginals. Equality of the
global covariance matrices is not asserted.

The tagLikely finite average, junction, and sails then give equality
of the actual proceedsA values whenever the reserve choices agree on
that molecule's whole ground. Garden.sails is the needed input to
Greenbelt.repays.

The direct Garden proof is reproduced here. The internal analytic
proofs of Crop.same_cov and Clump.complete, and the Gaussian marginal
construction used by Pond.orbit, remain explicitly imported suppliers
of this unit.

Source:
[Garden](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Garden.lean).

## 5. From the integrated physical density to the averaged gas

### 5.1 Every original record remains in the molecule

The source Molecule is a finite set of complete Head records. Its
four branches retain packet Stores, incoming forced identifiers, the
complete LogIndex records, and WarningAt records. Matter.areas assigns
each head its actual full footprint; Matter.ground takes their union.

For this fixed-forest calculation, take the source Coat X with
X.x = α, X.width = o.K and X.V = V. The Cash H has these same
scale and width parameters.

The source roster is the Stores assembled from all seed records; the
old forced identifiers are retained separately in Matter.own(s).
The troupe predicate imposes the full layout, sealed old-forced
records, and incidence conditions. Its standsIn predicate adds
connectedness, nonemptiness, and the complete flag-intersection
condition. The actual integrated activity is

\[
 \operatorname{proceedsA}(R,X,W,o.a,Q.\operatorname{halo},Q.\operatorname{table},s)
 =
 \begin{cases}
   \operatorname{amountP}(R,X,W,o.a,Q.\operatorname{halo},Q.\operatorname{table},s),
   &\operatorname{standsIn}(X,R,Q.\operatorname{halo},s),\\
   0,&\text{otherwise}.
 \end{cases}
\]

For a finite family of molecules, ejections requires both pairwise
disjoint full grounds and exact coverage of all flags of V, and then
takes the product of all their proceedsA.

Matter.Propels.climates and Manifesto.cap_iff prove the equivalence between the
global valid layout and the component layouts. Amounts compares each
component's planted data with the full layout. The H.vista locality
field is used here; the equality is not obtained by changing the
external field separately in each factor.

H.red_carpet supplies the integrated fixed-forest factorization.
Amass.crew constructs the molecule from the original stores,
old-forced finite set, and regular lists. Its obtainBack inverse
recovers them on valid layouts. The proof then uses Coat.perK and Coat.sum_tangible for the actual
Coat with H supplied, and the original allocation's each and total
identities, followed by reindexing by actual connected parts.
Every term outside the reindexing image is proved zero.

The result real_push is the convergent identity

\[
 \operatorname{HasSum}\left(
  Z\longmapsto
  \operatorname{overhead}(X,R,Q.\operatorname{table})\,
  \operatorname{ejections}(R,X,W,o.a,Q.\operatorname{halo},Q.\operatorname{table},Z),
  \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

HasSum here is the source assertion that the unordered series
converges to the displayed value. For real scalar families it also
supplies the absolute summability needed below.

### 5.2 Average only after the local dependence is proved

The source prism is the empty-seed Coat at the chosen external V
and forest. Greenbelt defines

\[
\begin{aligned}
 \operatorname{poolA}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},s)
 &=
 \operatorname{likely}_{r:\operatorname{Reserve}S}
 \operatorname{proceedsA}
 \bigl(R,\operatorname{prism}(T,\alpha,\chi,o.K,V,\operatorname{allot}r),W,o.a,Q.\operatorname{halo},Q.\operatorname{table},s\bigr),\\
 \operatorname{festival}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},Z)
 &=
 \begin{cases}
 \displaystyle\prod_{s\in Z}\operatorname{poolA}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},s),
 &\operatorname{joints}(T,R,Q.\operatorname{halo},\operatorname{radiusB}\alpha,Z)
 \ \text{and}\ \operatorname{permitsA}(\alpha,V,Z),\\
 0,&\text{otherwise}.
 \end{cases}
\end{aligned}
\]

Joints imposes full-ground disjointness and the component conditions;
permitsA is equality between the union of all roster flags and the
complete RG.flags at V.

On that exact predicate, Garden.sails and jurisdictions give

\[
 \operatorname{likely}_{r:\operatorname{Reserve}S}
   \operatorname{ejections}
   \bigl(R,\operatorname{prism}(T,\alpha,\chi,o.K,V,\operatorname{allot}r),
         W,o.a,Q.\operatorname{halo},Q.\operatorname{table},Z\bigr)
 =
 \prod_{s\in Z}\operatorname{poolA}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},s)
 =
 \operatorname{festival}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},Z).
\]

Outside the predicate, both sides are zero. This is repays.

All individual forests have the same overhead by Section 2. The
finite linear combination of the real_push sums is legitimate by
hasAvg. Since each forest has the same physical push, likely_constant
gives Greenbelt.organizes:

\[
 \operatorname{HasSum}\left(
 Z\longmapsto
 \operatorname{overhead}(X,R,Q.\operatorname{table})\,
 \operatorname{festival}(T,\alpha,\chi,o.K,Q.\operatorname{table},V,R,W,o.a,Q.\operatorname{halo},Z),
 \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

Sources:
[Matter](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Matter.lean),
[Manifesto](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Manifesto.lean),
[Amass](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Amass.lean),
[Greenbelt](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Greenbelt.lean).

## 6. Separate the full thin and forced alphabets

Sprung names the actual forest-averaged activity H.spawn. If it is
nonzero, some reserve has a nonzero individual proceedsA. The
resident lemma therefore supplies the actual connected support,
valid roster, and exact equality

\[
 (\operatorname{roster}s).\operatorname{flags}
 =
 \operatorname{RG.flags}(\operatorname{temp}\alpha,V)
   \cap H.\operatorname{unionP}(s).
\]

The source ThinP consists of nonempty supports with empty roster
flags. ThickP consists of nonempty supports with nonempty roster
flags. EntriesPool and depositsPool are H.spawn on these two exact
subtypes. No sign assumption is imposed on either activity.

For a finite forced family A, H.tall A is the union of all largeAt
supports and H.inventory A the union of all roster flags.
The source bankedPool is the complete forced hard-core product,
multiplied by the test that this inventory equals every flag of V.
The source ignoresPool is the thin activity set to zero exactly
when its entire smallAt support meets H.tall A.

Writing out the source definitions gives

\[
\begin{aligned}
 H.\operatorname{inletPool}(\chi,V,(A,U))
 &=
 H.\operatorname{bankedPool}(\chi,V,A)\,
 \operatorname{Gas.value}
 \bigl(\operatorname{blocked}H.\operatorname{smallAt},
       H.\operatorname{ignoresPool}(\chi,V,A),U\bigr),\\
 H.\operatorname{ignoresPool}(\chi,V,A,i)
 &=
 \begin{cases}
 H.\operatorname{entriesPool}(\chi,V,i),
 &H.\operatorname{smallAt}(i)\cap H.\operatorname{tall}(A)=\varnothing,\\
 0,&\text{otherwise}.
 \end{cases}
\end{aligned}
\]

The binders map unions the forced and thin molecules. It is injective
because their flag types are disjoint. Family_pool keeps all three
hard-core requirements: forced with forced, thin with thin, and thin
with forced. Terms outside the binder image are zero by resident.
In coast_inPool, the source O is an arbitrary fixed forest for
S.ratio. Its Coat is the literal prism at the same α, χ, o.K and V.
Thus coast_inPool gives

\[
 \operatorname{HasSum}\left(
 (A,U)\longmapsto
 \operatorname{overhead}(\operatorname{prism}(T,\alpha,\chi,o.K,V,O),R,Q.\operatorname{table})\,
 H.\operatorname{inletPool}(\chi,V,(A,U)),
 \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

Sources:
[Colony](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Colony.lean),
[Sprung](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Sprung.lean),
[Toll](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Toll.lean).

## 7. The convergent logarithm has the actual averaged coefficients

The source Renewed j a δ e H contains \(a\geq0\), \(e>0\), the supplied
thin Ready estimate at exponent \(a+e\), the corresponding broad
estimate, two degree and merge bounds, and

\[
 a+e+\delta\leq Q.\operatorname{exp}.
\]

In particular, the source Ready parameter here is exactly \(1/2\).
It includes positivity of δ and of Q.overture, the full support
geometry, and the degree bound

\[
 \frac{4(2\operatorname{radiusB}\alpha+1)^4\,
       Q.\operatorname{overture}(L,\mu,\alpha,j)}
      {\delta}
 \leq \frac12.
\]

The first estimate needed after forest averaging is elementary but
must apply to the actual activities. For any finite nonempty source
type A and real P with \(|P(i)|\leq t\), poleIncome gives

\[
 \left|\frac{1}{\#A}\sum_{i:A}P(i)\right|
 \leq\frac{1}{\#A}\sum_{i:A}|P(i)|
 \leq\frac{\#A\,t}{\#A}=t.
\]

Applying this to each whole proceedsA gives renew:

\[
 \left|H.\operatorname{entriesPool}(\chi,V,i)\right|
 \leq H.\operatorname{thinPay}(j,i),
 \qquad
 \left|H.\operatorname{depositsPool}(\chi,V,i)\right|
 \leq H.\operatorname{broadPay}(j,i).
\]

First_logsPool therefore proves Ready for the actual entriesPool,
with the same numerical constants.

A source Clusters ThinP value is a nonempty numbered tuple of thin
labels. The source tuple has domain Option (Fin m), consisting of its
distinguished root none and its m other numbered positions. Thus its
length is \(m+1\). For the source tuple v, trainedPool is the
literal connected coefficient

\[
 H.\operatorname{trainedPool}(\chi,V,(m,v))
 =
 \frac{\operatorname{coefficient}(H.\operatorname{seam},v)}
      {(m+1)!}
 \prod_{i:\operatorname{Option}(\operatorname{Fin}m)}
 H.\operatorname{entriesPool}(\chi,V,v(i)).
\]

The coefficient is the signed connected graph sum from the
preceding repeated-Mayer unit; all repeated labels and their
numbered occurrences remain in v.

The source homesteadPool is the total thin gas. The price_log
theorem and first_logsPool yield

\[
\begin{aligned}
 H.\operatorname{homesteadPool}(\chi,V)
 &=
 \exp\!\left(
 \sum_{i:\operatorname{Clusters}(H.\operatorname{ThinP})}
 H.\operatorname{trainedPool}(\chi,V,i)\right)>0,\\
 \log H.\operatorname{homesteadPool}(\chi,V)
 &=
 \sum_{i:\operatorname{Clusters}(H.\operatorname{ThinP})}
 H.\operatorname{trainedPool}(\chi,V,i).
\end{aligned}
\]

The source lossesPool A keeps precisely those same cluster terms
whose full union of supports meets H.tall A:

\[
 H.\operatorname{lossesPool}(\chi,V,A,u)
 =
 \begin{cases}
 0,&\operatorname{unionOf}(H.\operatorname{smallAt},u.2)\cap H.\operatorname{tall}(A)
       =\varnothing,\\
 H.\operatorname{trainedPool}(\chi,V,u),&\text{otherwise}.
 \end{cases}
\]

Here u.1 is the tuple size minus one and u.2 is its complete numbered
tuple, exactly as in the source Clusters type; unionOf takes the union
of smallAt over every numbered occurrence.

Restores_log gives the exact deleted-gas identity

\[
 \operatorname{Gas.total}
 \bigl(H.\operatorname{seam},H.\operatorname{ignoresPool}(\chi,V,A)\bigr)
 =
 H.\operatorname{homesteadPool}(\chi,V)\,
 \exp\!\left(-\sum_u H.\operatorname{lossesPool}(\chi,V,A,u)\right).
\]

Its absolute tail after the source size index m is bounded by

\[
 \#H.\operatorname{tall}(A)\,
 Q.\operatorname{overture}(L,\mu,\alpha,j)
 \frac{(1/2)^m}{1-1/2}
 =
 2\,\#H.\operatorname{tall}(A)\,
 Q.\operatorname{overture}(L,\mu,\alpha,j)(1/2)^m .
\]

The source siegePool multiplies this expression by bankedPool.
Fiberwise absolute summation in rampartPool now gives

\[
 \operatorname{HasSum}\left(
 A\longmapsto
 \operatorname{overhead}(\operatorname{prism}(T,\alpha,\chi,o.K,V,O),R,Q.\operatorname{table})\,
 H.\operatorname{bankedPool}(\chi,V,A)\,
 H.\operatorname{homesteadPool}(\chi,V)\,
 e^{-\sum_uH.\operatorname{lossesPool}(\chi,V,A,u)},
 \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

Source:
[Toll](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Toll.lean),
with the numerical premise in
[Fire](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fire.lean).

## 8. The signed exponential keeps both kinds of multiplicity

The source Chapter is the disjoint union of ThickP and the numbered
thin clusters. The source Chainbook is Reps Chapter: a finite set of
distinct Chapter keys, together with a natural number attached to
each selected key. That number is the extra multiplicity; its actual
multiplicity is one plus that number.

Here ι is the source alphabet type, w : ι → ℝ its signed weight,
and r : Reps ι a source repeated object. The literal manyW definition is

\[
 \operatorname{manyW}(w,r)
 =
 \prod_{i\in r.1}
 \frac{w(i)^{\,r.2(i)+1}}{(r.2(i)+1)!}.
\]

The source colognePool weight is depositsPool on the forced branch
and minus trainedPool on the cluster branch. Thus each repeated
cluster carries its full connected coefficient with the minus sign
from the deleted logarithm. The factorial inside trainedPool counts
the numbered thin occurrences. The factorial in manyW counts
repetitions of the entire cluster key. They perform different jobs.

For a fixed key, summing all positive multiplicities gives

\[
 \sum_{m=0}^{\infty}\frac{w(i)^{m+1}}{(m+1)!}
 =
 e^{w(i)}-1.
\]

Under the explicit premise Summable w, Expanse.concert first proves
absolute summability of the repeated family, then expands over all
finite sets of distinct keys:

\[
\begin{aligned}
 \sum_{r:\operatorname{Reps}\iota}\operatorname{manyW}(w,r)
 &=
 \sum_{A:\operatorname{Finset}\iota}\prod_{i\in A}\bigl(e^{w(i)}-1\bigr)\\
 &=
 \exp\!\left(\sum_{i:\iota}w(i)\right).
\end{aligned}
\]

There is no additional factorial of \(\#A\).

The source Fresh condition enforces multiplicity one for every
old-forced key, mutual separation of the old-forced supports, and
incidence of every selected cluster with the union of those
old-forced supports. BookFoot is the whole forced support or the
whole support union of the numbered cluster. Library is the union
of bookFoot over every selected Chapter key.

The source truthfulPool is manyW colognePool when Fresh holds and
the complete old inventory equals all flags of V, and is zero
otherwise. Letter.hint inserts every original forced key exactly
once and joins the repeated cluster object. Its inverse recovers
the original forced family and all cluster counts.

For the source forced family A and repeated cluster object s,
truthPool identifies the term exactly:

\[
 H.\operatorname{truthfulPool}(\chi,V,\operatorname{hint}(A,s))
 =
 H.\operatorname{bankedPool}(\chi,V,A)\,
 \operatorname{manyW}\bigl(-H.\operatorname{lossesPool}(\chi,V,A),s\bigr).
\]

If a selected cluster misses the forced union, the right side is
zero through lossesPool, and the left side is zero through Fresh.
This is the incidence test before the connected regrouping.

SavablePool establishes the absolute sums needed for the
rearrangement. BouquetPool gives

\[
 \operatorname{HasSum}\left(
 r\longmapsto
 \operatorname{overhead}(\operatorname{prism}(T,\alpha,\chi,o.K,V,O),R,Q.\operatorname{table})\,
 H.\operatorname{homesteadPool}(\chi,V)\,
 H.\operatorname{truthfulPool}(\chi,V,r),
 \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

Sources:
[Expanse](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Expanse.lean),
[Powder](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Powder.lean),
[Catkin](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Catkin.lean).

## 9. Reconnect the complete repeated books

Now r : H.Chainbook is the source repeated book and U is a finite
set of such books. Letter.shard decomposes r into the connected
components of its complete H.bookFoot overlap graph. LiftRep retains
every original extra multiplicity in its component. OpenRep takes
their union and restores the same counts.

The two source inverse statements are

\[
 \operatorname{openRep}(\operatorname{shard}(H.\operatorname{bookFoot},r))=r,
 \qquad
 \operatorname{shard}(H.\operatorname{bookFoot},\operatorname{openRep}U)=U
 \quad\text{when }\operatorname{Letter.Valid}(H.\operatorname{bookFoot},U).
\]

Valid requires disjoint key sets, connected nonempty component
supports, and pairwise disjoint complete libraries. For the source
weight w : H.Chapter → ℝ, disjoint key sets give prices_union:

\[
 \operatorname{manyW}(w,\operatorname{openRep}U)
 =
 \prod_{r\in U}\operatorname{manyW}(w,r).
\]

Every exponent and factorial is copied exactly once.

Melt proves the inventory of each book lies in its library.
Aurora.ties proves Fresh for the union exactly when Fresh holds in
every component: the incidence point of a cluster and an old
forced support puts them in the same full-support component.

The source statesPool is the exact local inventory equation

\[
 H.\operatorname{inventory}(r.1.\operatorname{toLeft})
 =
 \operatorname{RG.flags}(\operatorname{temp}\alpha,V)
 \cap H.\operatorname{library}(r).
\]

It follows from the global inventory equation and disjoint full
libraries; conversely, the local equations plus their global union
recover the complete flags. The source smilesPool is the signed
manyW value when Fresh, connectedness, and statesPool all hold.
The source eruptedPool checks the union of every component
inventory against all flags. CanopyPool is the product of
smilesPool when Valid and eruptedPool hold, and zero otherwise.

Book_associatedPool proves

\[
 H.\operatorname{canopyPool}(\chi,V,U)
 =
 H.\operatorname{truthfulPool}(\chi,V,\operatorname{openRep}U)
 \quad\text{when }\operatorname{Letter.Valid}(H.\operatorname{bookFoot},U).
\]

Every nonzero Fresh connected component contains an original
forced key: if it contained only clusters, Fresh would require
each cluster to meet an empty old-forced union. Its inventory is
therefore nonempty. This fact is needed for the fixed final alphabet.

Reindexing by shard, using the inverse statements and the
zero-outside-image proof, gives convoyPool:

\[
 \operatorname{HasSum}\left(
 U\longmapsto
 \operatorname{overhead}(\operatorname{prism}(T,\alpha,\chi,o.K,V,O),R,Q.\operatorname{table})\,
 H.\operatorname{homesteadPool}(\chi,V)\,
 H.\operatorname{canopyPool}(\chi,V,U),
 \ S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V
 \right).
\]

The quantitative excels bounds are separate absolute-value
estimates for these very same complete books. No positivity of
smilesPool or canopyPool is assumed.

Sources:
[Towns](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Towns.lean),
[Melt](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Melt.lean),
[Bulkhead](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Bulkhead.lean),
[Aurora](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Aurora.lean).

## 10. The stable countable alphabet gives exactly the same forced gas

For the final source export, I : Rep G f is the fixed reference
incoming representation and R is the current incoming representation.
Retain the exact Song.Embassy binding:
H : Cash W s μ L Q o α T I is the fixed old Cash and
J : Cash W s μ L Q o α T R is the current Cash. In this binding
s is the scale variable and α is the Cash intake parameter.
The source X : Match.Alliance H J 1 0 gives the exact correspondence
between their full alphabets and supports. The source p : BudgetPoint
is the output budget, and γ : ℝ multiplies the low-order receipt.

The source Leaf J consists of Chainbook J values with nonempty old
inventory. Annual H is Leaf H together with a padding branch
\(\mathbb N\times\operatorname{Site}c\). Badge is a bijection from
\(\mathbb N\) to Annual H. The reserve data on genuine leaves retain
the entire support and inventory; the extra test is true. The
padding branch has zero activity and false extra test.

The source gate H X is the full Leaf equivalence. Its associated
embedding is

\[
 \operatorname{visa}H X
 =
 (\operatorname{badge}H)^{-1}
 \circ\operatorname{inl}
 \circ(\operatorname{gate}H X)^{-1}.
\]

Crowned identifies the genuine encoded activity with J.smilesPool.
Admitted preserves the exact library and inventory.

Assume the source threshold equality
\(p.\operatorname{threshold}=\operatorname{Pressure.temp}s\)
and Cash.Renewed n a δ e J, with n its natural-number bound order.
The Captain derivative order j used below is a separate natural number.
For a finite set of genuine
leaves, present proves that the
ordinary Activities admissibility condition is equivalent to
pairwise disjoint whole libraries together with eruptedPool.
The source parted lemma obtains disjoint underlying key sets from
disjoint libraries: every Chapter support is nonempty, so a shared
key would produce a site shared by the two libraries.

Occupied therefore identifies each full gasOccurrence with the
corresponding canopyPool term. Canopy_range and output_range
prove that every nonzero term on either side belongs to the
genuine-leaf image. Hence inundated is an equality of the complete
unordered sums:

\[
 \bigl((\operatorname{posting}pH).\operatorname{read}
       (\operatorname{plusone}H X\chi\gamma)\bigr).
       \operatorname{gas}(p,V)
 =
 \sum_U J.\operatorname{canopyPool}(\chi,V,U).
\]

The symbols posting and plusone are the source listing and source
values assembled in Section 12.

The only division used to obtain summability here is by the
strictly positive product of overhead and homesteadPool. The
forced gas and the full physical integral are never divided out.

Source:
[Syllabus](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Syllabus.lean).

## 11. Every regular logarithm and path atom has its exact sign

The source Captain supplies the unmasked regular cluster functions
and their budgets. Its gloryBudget identity says that their masked
values give exactly J.trainedPool, using the whole reachability
support. This analytic producer is retained as an explicit input.

Cash.fragrances in Powder is the complete numbered thin-tuple type;
Octet uses it, and perf is the
whole union support. Locate chooses a site in that whole support
once. The source sequence is the negative of the current
unmasked stream, transported by the exact tuple equivalence
furrow. For the source z : H.fragrances and the same complete V,
valueDue therefore gives

\[
 \operatorname{masked}\bigl(
   p.\operatorname{threshold},
   (\operatorname{locate}H\,z).\operatorname{support},
   \operatorname{sequence}H X\chi\,z\bigr)(V)
 =
 -J.\operatorname{trainedPool}(\chi,V,X.\operatorname{furrow}(z)).
\]

The relevant premise is
\(p.\operatorname{threshold}=\operatorname{Pressure.temp}s\).
Furrow is bijective, so summon gives the exact sum

\[
 \sum_{z:H.\operatorname{fragrances}}
 \operatorname{masked}\bigl(
   p.\operatorname{threshold},
   (\operatorname{locate}H\,z).\operatorname{support},
   \operatorname{sequence}H X\chi\,z\bigr)(V)
 =
 -\log J.\operatorname{homesteadPool}(\chi,V).
\]

The other branch of Magazine is the complete Songbook: the low-order
receipt and all cubic, quartic, and loop atoms. Their literal weights
are

| Source family | Weight |
| --- | ---: |
| Low-order receipt | \(-\gamma\) |
| Full cubic atom series | \(-R.\beta\) |
| Full quartic atom series | \(-R.\beta\) |
| Full loop atom series | \(-1\) |

The source billOf is the signed-coordinate average of the
extensive complete atom series. Procession.allocated sums its
actual placements and masks; it does not use only their low-order
Taylor jets. Procession.literalScore gives the sum of the Songbook branch:

\[
 -\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)
 -R.\beta\left(
     \operatorname{billOf}(p,T.\operatorname{down.cubic},V)
    +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)
   \right)
 -\operatorname{billOf}(p,T.\operatorname{down.loop},V).
\]

Combining both disjoint branches yields language:

\[
\begin{aligned}
 \sum_{i:\operatorname{Magazine}H}\operatorname{masked}
 \bigl(p.\operatorname{threshold},
       (\operatorname{scaleT}pH\,i).\operatorname{support},
       \operatorname{opus}H X\chi\gamma\,i\bigr)(V)
 ={}&
 -\log J.\operatorname{homesteadPool}(\chi,V)\\
 &-\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)\\
 &-R.\beta\left(
       \operatorname{billOf}(p,T.\operatorname{down.cubic},V)
      +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)
     \right)\\
 &-\operatorname{billOf}(p,T.\operatorname{down.loop},V).
\end{aligned}
\]

The source hypotheses include the full T.down.Bounds, positive
analytic width, \(p.\operatorname{order}\leq j\), the threshold
equality, Captain, and Renewed. This identity is conditional on
their actual producers.

Sources:
[Tassel](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Cadre/Tassel.lean),
[Octet](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Octet.lean),
[Score](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Score.lean),
[Procession](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Procession.lean).

## 12. The two finite-average normalizations are different

The source Signed is the finite signed-coordinate symmetry type.
Seat c is Signed × Site c. A Seat acts by its whole translated
signed pull on V.

The source factor in an extensive layer is

\[
 \operatorname{factor}=\frac1{\#\operatorname{Signed}},
 \qquad
 \operatorname{layer}(w,V)
 =
 \frac1{\#\operatorname{Signed}}
 \sum_{t:\operatorname{Seat}c}\sum_iw(i,t.\operatorname{view}V).
\]

The translation sum is extensive. By contrast, the source Rim used
to distribute an already complete invariant function is

\[
 \operatorname{Rim}c
 =
 \frac1{\#\operatorname{Seat}c}
 =
 \frac1{\#\operatorname{Signed}\,\#\operatorname{Site}c}.
\]

Choir applies Rim to the entire source function after Seat.view.
These two constants cannot be interchanged.

Embassy.harmony proves that the full log homesteadPool is unchanged
by every Seat. Its proof uses the actual covariance of poolA under
the intake label permutation, followed by the bijection of every
numbered cluster tuple. Bill_spread similarly reindexes every atom
placement, and layer_spread reindexes every Seat. Thus the entire
right side of language has the same value at every Seat.view V.

Voices sums the full masked choir over every Seat and label.
Since the scalar in language is independent of the Seat, its
coefficient is exactly

\[
 \sum_{t:\operatorname{Seat}c}\operatorname{Rim}c
 =
 \frac{\#\operatorname{Seat}c}{\#\operatorname{Seat}c}=1.
\]

The source pennant is a bijection
\(\mathbb N\simeq\operatorname{Seat}c\times\operatorname{Magazine}H\).
Posting uses the full transported supports and the fixed forced
reserve. Plusone supplies choir and the fixed-alphabet forced fuse.
No average of a partial scalar factor is used.

Let r now denote exactly the local source variable in
Embassy.forward:

\[
 r=(\operatorname{posting}pH).\operatorname{read}
     (\operatorname{plusone}H X\chi\gamma).
\]

Then the full regular additive action is

\[
\begin{aligned}
 r.\operatorname{additive}(p,V)
 ={}&
 -\log J.\operatorname{homesteadPool}(\chi,V)\\
 &-\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)\\
 &-R.\beta\left(
       \operatorname{billOf}(p,T.\operatorname{down.cubic},V)
      +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)
     \right)\\
 &-\operatorname{billOf}(p,T.\operatorname{down.loop},V).
\end{aligned}
\]

Sources:
[Embassy](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Embassy.lean),
[Channels](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Channels.lean).

## 13. The final scalar and the complete exponent cancellation

Fix the source forest O used only to express the forest-independent
scalar. Embassy.token and weighty are

\[
\begin{aligned}
 \operatorname{token}(J,\chi,O)
 ={}&
 \operatorname{prefactor}(S,G,R.\beta)\,
 e^{R.v\,\#\operatorname{Site}f}\\
 &{}\times
 \bigl(\operatorname{prism}(T,s,\chi,o.K,1,O)\bigr).
          \operatorname{deducted}(Q.\operatorname{table},R.\beta),\\
 \operatorname{weighty}(J,\chi,O)
 ={}&
 \frac{\log\operatorname{token}(J,\chi,O)}
      {\#\operatorname{Site}c}.
\end{aligned}
\]

Its complete scalar decomposition is therefore

\[
\begin{aligned}
 &\operatorname{weighty}(J,\chi,O)\,\#\operatorname{Site}c\\
 &\quad=
 -\#\operatorname{Bond}c\,\log S.\operatorname{penaltyZ}(R.\beta,G)
 +R.v\,\#\operatorname{Site}f\\
 &\qquad\quad
 +\#O.\operatorname{Free}\,\log\operatorname{measure\_g}
       (Q.\operatorname{table},R.\beta)\\
 &\qquad\quad
 -\frac12\log\det\left[
 \bigl(\operatorname{prism}(T,s,\chi,o.K,1,O)\bigr).
       \operatorname{blank.plate}\right].
\end{aligned}
\]

All logarithm arguments are positive under the actual Cash
hypotheses. For the vacuum determinant, Dye.bowed supplies the blank
Coat manifest, J.laws.data.localP supplies its Port, Port.sails.scale
supplies the full positive quadratic bound in Allow, and Control.definite
gives a positive-definite plate and hence positive determinant.
This coercivity premise is separate from the unimodular identity.
Expanding the chart factor exactly gives

\[
\begin{aligned}
 \log\operatorname{measure\_g}(Q.\operatorname{table},R.\beta)
 ={}&
 \log Q.\operatorname{table.scale}\\
 &+\#G.\operatorname{ColorIndex}
 \left(\frac12\log(2\pi)-\frac12\log R.\beta\right).
\end{aligned}
\]

Thus the blocking normalization, incoming extensive vacuum scalar,
full color Gaussian normalization, chart density, and full vacuum
determinant all survive in the outgoing scalar.

The source grants theorem is the exact baseline identity

\[
\begin{aligned}
 &\operatorname{overhead}
   \bigl(\operatorname{prism}(T,s,\chi,o.K,V,O),R,Q.\operatorname{table}\bigr)\\
 &\quad=
 \exp\!\left(
  \operatorname{weighty}(J,\chi,O)\,\#\operatorname{Site}c
  -R.\beta\,\operatorname{averaged}
     \left(x\longmapsto
       \sum_{i:\operatorname{Pressure.Cell}c}
       T.\operatorname{down.baseTerm}
         (T.\operatorname{low},p,\operatorname{pull}x\,0\,V,i)
     \right)
 \right).
\end{aligned}
\]

Here averaged is the source normalized Signed sum. The source chan
identity decomposes the whole coarse path action:

\[
\begin{aligned}
 T.\operatorname{down.inChannels}(T.\operatorname{low},p,R.\beta,V)
 ={}&
 R.\beta\,\operatorname{averaged}
     \left(x\longmapsto
       \sum_{i:\operatorname{Pressure.Cell}c}
       T.\operatorname{down.baseTerm}
        (T.\operatorname{low},p,\operatorname{pull}x\,0\,V,i)
     \right)\\
 &+R.\beta\left(
       \operatorname{billOf}(p,T.\operatorname{down.cubic},V)
      +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)
     \right)\\
 &+\operatorname{billOf}(p,T.\operatorname{down.loop},V).
\end{aligned}
\]

Substitute this and the full additive action into the exponent
appearing in earlyValue. Writing every cancellation explicitly,

\[
\begin{aligned}
 &\operatorname{weighty}(J,\chi,O)\,\#\operatorname{Site}c
 -T.\operatorname{down.inChannels}(T.\operatorname{low},p,R.\beta,V)
 -r.\operatorname{additive}(p,V)
 -\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)\\
 &=
 \operatorname{weighty}(J,\chi,O)\,\#\operatorname{Site}c\\
 &\quad
 -R.\beta\,\operatorname{averaged}
     \left(x\longmapsto
       \sum_{i:\operatorname{Pressure.Cell}c}
       T.\operatorname{down.baseTerm}
        (T.\operatorname{low},p,\operatorname{pull}x\,0\,V,i)
     \right)\\
 &\quad
 -R.\beta\left(\operatorname{billOf}(p,T.\operatorname{down.cubic},V)
             +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)\right)
 -\operatorname{billOf}(p,T.\operatorname{down.loop},V)\\
 &\quad
 +\log J.\operatorname{homesteadPool}(\chi,V)
 +\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)\\
 &\quad
 +R.\beta\left(\operatorname{billOf}(p,T.\operatorname{down.cubic},V)
             +\operatorname{billOf}(p,T.\operatorname{down.quartic},V)\right)
 +\operatorname{billOf}(p,T.\operatorname{down.loop},V)\\
 &\quad
 -\gamma\,\operatorname{Collection.receipt}(T.\operatorname{down},T.\operatorname{low},p,V)\\
 &=
 \operatorname{weighty}(J,\chi,O)\,\#\operatorname{Site}c\\
 &\quad
 -R.\beta\,\operatorname{averaged}
     \left(x\longmapsto
       \sum_{i:\operatorname{Pressure.Cell}c}
       T.\operatorname{down.baseTerm}
        (T.\operatorname{low},p,\operatorname{pull}x\,0\,V,i)
     \right)
 +\log J.\operatorname{homesteadPool}(\chi,V).
\end{aligned}
\]

The source local variables in forward are
\(y=\operatorname{overhead}
(\operatorname{prism}(T,s,\chi,o.K,V,O),R,Q.\operatorname{table})\)
and \(C=J.\operatorname{homesteadPool}(\chi,V)\).
They are both strictly positive, so exponentiating the last line
gives \(yC\) exactly.

Now use the complete forced gas equality from Section 10 and the
absolutely convergent convoyPool sum:

\[
\begin{aligned}
 &\operatorname{earlyValue}
   (\operatorname{posting}pH,T.\operatorname{down},T.\operatorname{low},
    p,\operatorname{plusone}H X\chi\gamma,R.\beta,
    \operatorname{weighty}(J,\chi,O),\gamma,V)\\
 &=yC\,r.\operatorname{gas}(p,V)\\
 &=yC\sum_UJ.\operatorname{canopyPool}(\chi,V,U)\\
 &=\sum_UyC\,J.\operatorname{canopyPool}(\chi,V,U)\\
 &=S.\operatorname{push}\ R.\beta\ R.\operatorname{eval}\ V.
\end{aligned}
\]

This is Embassy.forward for every complete coarse configuration V.
It includes every flag, every forced cluster, and the complete
normalization.

Source:
[Embassy](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Embassy.lean).

## 14. What this unit establishes, and its remaining inputs

The reproduced direct route establishes the exact physical
fixed-scale identity, the unaltered all-field forced gas, and the
regular and scalar terms that make the exponent close. The
following analytic inputs retain their distinct status.

- Cash supplies the original physical intake, allocation,
  fixed-forest integration and absolute bounds. The path from
  those fields to real_push has been read, but this unit does not
  reprove every numerical producer of Cash.
- Garden uses Crop.same_cov, Clump.complete, and Pond.orbit for
  complete local Gaussian dependence. Their internal analytic
  proofs are not reproduced in this unit.
- Renewed is produced by the actual certification and scale
  estimates. This unit checks its use for the averaged activities,
  the convergent logarithm, and the actual repeat regroupings.
- Captain and gloryBudget produce the unmasked regular stream and
  its equality to the actual trainedPool. The full physical Taylor
  extraction and paid nonlinear remainders are separate.
- Embassy.loaded additionally proves a quantitative Collection.Local
  estimate at its displayed provisional perturbation size. It does
  not assert the later reset-width estimate. VerifiedReset.Evaluation
  still requires the actual subsequent reset hypotheses.
- No claim about the full ultraviolet history, infinite-volume
  uniqueness, or a mass gap follows from this fixed-scale equality.

The accompanying registry binds the files and exact declaration
locations used here to both pinned source copies. Its checker
verifies lexical identity and recorded references; it does not
elaborate Lean or certify the mathematical argument. The original
official compiler replay remains a separately monitored process.
