// Independent exact rank and CAR checks; no dependencies, no numerical tolerances.
const P=1009n;
const mod=x=>((x%P)+P)%P;
function pow(a,n){let b=1n;while(n){if(n&1n)b=mod(a*b);a=mod(a*a);n>>=1n}return b}
function rank(a){a=a.map(row=>row.map(mod));let r=0;for(let j=0;j<a[0].length&&r<a.length;j++){let i=r;while(i<a.length&&a[i][j]===0n)i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];let v=pow(a[r][j],P-2n);for(let k=j;k<a[r].length;k++)a[r][k]=mod(a[r][k]*v);for(let l=r+1;l<a.length;l++){let t=a[l][j];if(t)for(let k=j;k<a[l].length;k++)a[l][k]=mod(a[l][k]-t*a[r][k]);}r++}return r}
const mat=(r,c)=>Array.from({length:r},()=>Array(c).fill(0n));
function mul(a,b){let c=mat(a.length,b[0].length);for(let i=0;i<a.length;i++)for(let k=0;k<b.length;k++)if(a[i][k])for(let j=0;j<b[0].length;j++)c[i][j]+=a[i][k]*b[k][j];return c}
function eye(n){let a=mat(n,n);for(let i=0;i<n;i++)a[i][i]=1n;return a}
const eq=(a,b)=>a.every((row,i)=>row.every((v,j)=>v===b[i][j]));
function wspace(N){let D=N**3,a=mat(D,D);let id=(x,y,z)=>(x*N+y)*N+z;for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++){let t=[x,y,z],i=id(...t);a[i][i]+=6n;for(let l=0;l<3;l++)for(let d of [-1,1]){let u=t.slice(),v=u[l]+d,w=(v<0||v>=N)?-1n:1n;u[l]=(v+N)%N;a[i][id(...u)]-=w}}return a}
for(let N of [2,4,6]){let W=wspace(N);if(rank(W)!==W.length)throw Error('AP Wsp')}
for(let L of [1,2,3,4])for(let b of [1,2,3,5]){
 let D=2*L*b,H=mat(D,D),W=mat(b,b);for(let i=0;i<b;i++)for(let j=0;j<b;j++)W[i][j]=i===j?BigInt(2+i):0n;
 for(let i=0;i<2*L;i++)for(let u=0;u<b;u++)for(let v=0;v<b;v++){
    H[i*b+u][i*b+v]=BigInt((u+2)*(v+3)+i);if(i+1<2*L){let q=i%2===0?W[u][v]:u===v?-1n:0n;H[i*b+u][(i+1)*b+v]=q;H[(i+1)*b+v][i*b+u]=q}
 }
 let B=mat(D,b);for(let j=0;j<b;j++)B[j][j]=1n;
 let K=mat(D,D);for(let k=0;k<2*L;k++){for(let i=0;i<D;i++)for(let j=0;j<b;j++)K[i][k*b+j]=B[i][j];B=mul(H,B)}
 if(rank(K)!==D)throw Error('Krylov')
}
function sgn(x,i){let s=0;for(let j=0;j<i;j++)s+=(x>>j)&1;return s%2?-1n:1n}
function op(n,i,creation){let D=1<<n,A=mat(D,D);for(let x=0;x<D;x++){let q=(x>>i)&1;if(creation?!q:q)A[x^(1<<i)][x]=sgn(x,i)}return A}
function vecop(v,c){let A=mat(1<<v.length,1<<v.length);for(let i=0;i<v.length;i++){let B=op(v.length,i,c);for(let j=0;j<A.length;j++)for(let k=0;k<A.length;k++)A[j][k]+=v[i]*B[j][k]}return A}
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){let v=[[BigInt(a),BigInt(b)],[BigInt(c),BigInt(d)]],D=BigInt(a*d-b*c),F=mul(mul(mul(vecop(v[1],false),vecop(v[0],false)),vecop(v[0],true)),vecop(v[1],true)),Q=mat(4,4);Q[0][0]=D*D;if(!eq(F,Q))throw Error('vacuum projector')}
let P1=op(2,0,false),P2=op(2,1,false),C1=op(2,0,true),C2=op(2,1,true);
let L1=P1.map((r,i)=>r.map((v,j)=>v+C2[i][j])),L2=P2.map((r,i)=>r.map((v,j)=>v-C1[i][j])),Q=mul(L1,L2);
if(Q[0][0]!==-1n||Q[0][3]!==-1n||Q[3][0]!==1n||Q[3][3]!==1n)throw Error('raw pair');
if(!eq(mul(Q,Q),mat(4,4)))throw Error('nilpotent');
const result={allAPSpatialRanks:[8,64,216],exactKrylovCases:16,exactVacuumProjectorCases:1225,rawPairAndNilpotence:true};

console.log(JSON.stringify(result));
