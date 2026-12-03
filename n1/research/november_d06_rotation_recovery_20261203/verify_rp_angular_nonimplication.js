// Exact rational finite controls for the auxiliary all-axis RP product Gaussian.
// This is NOT a Wilson gauge measure.
const abs=x=>x<0n?-x:x;function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c;}return a;}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}let g=gcd(a,b);return [a/g,b/g];}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),sub=(a,[c,d])=>add(a,[-c,d]),mul=([a,b],[c,d])=>Q(a*c,b*d),div=(a,[c,d])=>mul(a,Q(d,c));
const zero=()=>Q(0),one=()=>Q(1),eq=([a,b],[c,d])=>a===c&&b===d;
function check(b,m){if(!b)throw Error(m);}
function Arow(N,i,j,m){let d=(i-j+N)%N;return Q(d===0?m*m+2*N*N:d===1||d===N-1?-N*N:0);}
function inverseCol(N,m){let B=Array.from({length:N},(_,i)=>Array.from({length:N+1},(_,j)=>j===N?Q(i===0?1:0):Arow(N,i,j,m)));for(let i=0;i<N;i++){let p=i;while(B[p][i][0]===0n)p++;[B[i],B[p]]=[B[p],B[i]];let b=B[i][i];B[i]=B[i].map(v=>div(v,b));for(let k=0;k<N;k++)if(k!==i){let c=B[k][i];B[k]=B[k].map((v,j)=>sub(v,mul(c,B[i][j])));}}return B.map(r=>r[N]);}
function psd(H){let A=H.map(r=>r.slice()),rank=0;for(let k=0;k<A.length;k++){let d=A[k][k];if(d[0]<0n)return [-1,rank];if(d[0]===0n){if(A[k].slice(k+1).some(v=>v[0]!==0n))return [-1,rank];continue;}rank++;for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++)A[i][j]=sub(A[i][j],div(mul(A[i][k],A[k][j]),d));}return [1,rank];}
let inverse=0,rp=0,anis=0;
for(let m of [1,2,3])for(let N of [6,8,10,12,16,20,24,32]){const v=inverseCol(N,m),G=v.map(q=>mul(Q(N),q));for(let i=0;i<N;i++){let x=zero();for(let j=0;j<N;j++)x=add(x,mul(Arow(N,i,j,m),v[j]));check(eq(x,Q(i===0?1:0)),"exact 1D Green inverse");check(G[i][0]>0n,"positive 1D Green");inverse++;}let H=Array.from({length:N/2},(_,i)=>Array.from({length:N/2},(_,j)=>G[i+j+1]));let [ok,rank]=psd(H);check(ok===1&&rank===2,"reflection cross covariance PSD rank two");rp++;if(N>=16){let ax=mul(G[0],G[5]),dia=mul(G[3],G[4]);check(sub(ax,dia)[0]>0n,"actual finite rational 3/5,4/5 angular anisotropy");anis++;}}
let seed=1907n;function rnd(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>8n)%BigInt(n));}
let loc=0,N=12,m=1;function P(x,y){return x.reduce((s,v,j)=>mul(s,Arow(N,v,y[j],m)),Q(1,BigInt(N)**4n));}
for(let k=0;k<1000;k++){const x=Array.from({length:4},()=>rnd(N)),y=Array.from({length:4},()=>rnd(N));let d=x.reduce((s,v,i)=>{let t=Math.abs(v-y[i]);return s+Math.min(t,N-t);},0);if(d>4){check(P(x,y)[0]===0n,"range four cross precision");loc++;}}
console.log(`PASS ${inverse} exact Green inverse/positivity entries, ${rp} reflection PSD rank-two cross matrices, ${anis} equal-radius angular differences, ${loc} range-four cross-precision zeros`);
