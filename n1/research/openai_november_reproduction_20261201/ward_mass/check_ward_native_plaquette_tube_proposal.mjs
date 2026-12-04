// Exact 66-digit intervals for one retained 2x2 spatial-plaquette tube at N=36.
const N=36,T=36,Q=116,S=10n**66n;
const F=(x)=>[x*S,x*S], ceil=(a,b)=>(a+b-1n)/b;
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]/S,ceil(a[1]*b[1],S)];
const by=(a,k)=>[a[0]*BigInt(k),a[1]*BigInt(k)];
const over=(a,b)=>{if(b[0]<=0n)throw Error("division");return [a[0]*S/b[1],ceil(a[1]*S,b[0])];};
const frac=(a,b)=>[a*S/b,ceil(a*S,b)];
function lograt(q){
 let t=[0n,0n];
 for(let j=0;j<256;j++)t=add(t,frac(2n,BigInt(2*j+1)*BigInt(q)**BigInt(2*j+1)));
 return [t[0],t[1]+1n]; // at 1/q <= 1/2, exact series tail < 10^-66
}
const beta=by(add(lograt(2),lograt(3)),8);
if(beta[1]>=F(15n)[0])throw Error("beta upper");
const B=over(beta,F(2n)),B2=mul(B,B);
let start=F(1n);const bi=[];
for(let n=0;n<=2*Q+2;n++){
 if(n)start=over(mul(start,B),F(BigInt(n)));
 let sum=start,t=start;
 for(let j=1;j<=180;j++){t=over(mul(t,B2),F(BigInt(j*(j+n))));sum=add(sum,t)}
 // The omitted exact 181st term for all n is <= (15/2)^362/(181!)^2 < 10^-66/2.
 sum=[sum[0],sum[1]+1n];bi.push(sum);
}
let fact=1n;for(let i=1n;i<=181n;i++)fact*=i;
if(2n*S*15n**362n>=2n**362n*fact**2n)throw Error("series tail");
const λ=Array.from({length:Q+1},(_,i)=>{if(i===0)return F(1n);const y=over(bi[i+1],bi[1]), z=mul(y,y);return mul(z,z);});
const local=bi.slice(1).map((a,j)=>over(by(a,2*(j+1)),by(beta,N**4)));
const W=Array.from({length:Q+1},(_,i)=>Array.from({length:Q+1},(_,j)=>{
 let a=[0n,0n];for(let k=Math.abs(i-j);k<=i+j;k+=2)a=add(a,local[k]);return a;
}));
let v=W[0].slice();
for(let r=1;r<T;r++){
 const d=v.map((a,i)=>mul(a,λ[i]));
 v=W.map(row=>row.reduce((total,a,j)=>add(total,mul(a,d[j])),[0n,0n]));
}
const Z=v[0], mean=over(v[1],by(v[0],2));
// Uniform pointwise kernel truncation error at this beta, relative to e^{-2 beta}.
if(32n*118n**2n*36n**78n>=16n**118n)throw Error("kernel tail");
const zSlack=F(10n)[0]/10n**47n, mSlack=F(1n)[0]/10n**8n;
if(Z[0]-zSlack<=frac(97260n,10n**45n)[1]||Z[1]+zSlack>=frac(97261n,10n**45n)[0])throw Error("full tube partition");
if(mean[0]-mSlack<=frac(91320n,100000n)[1]||mean[1]+mSlack>=frac(91322n,100000n)[0])throw Error("full tube trace");
const approx=(x)=>x.map(z=>Number(z)/Number(S));
if(Z[0]<=0n||mean[0]<frac(8n,10n)[1]||mean[1]>=S)throw Error("nontrivial tube");
console.log({N,terms:Q+1,Z:approx(Z),classFirstTrace:approx(mean)});

const Q8=Array.from({length:8},(_,i)=>Array.from({length:4},(_,j)=>(i%4===j?(i<4?1:-1):0)));
const unit=[1,0,0,0], conj=([a,b,c,d])=>[a,-b,-c,-d];
const qm=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const eq=(a,b)=>a.every((v,i)=>v===b[i]);
let seed=72,num=0;
const pick=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Q8[(seed>>>11)&7]};
for(let j=0;j<4096;j++){
 const g=[pick(),pick(),pick(),pick()],h=[pick(),pick(),pick(),pick()];
 const d=g.map((_,i)=>g.slice(i+1).reduce(qm,unit));
 const k=h.map((v,i)=>qm(qm(conj(d[i]),v),d[i]));
 const before=g.reduce(qm,unit),after=g.map((v,i)=>qm(v,h[i])).reduce(qm,unit);
 if(!eq(qm(conj(before),after),k.reduce(qm,unit)))throw Error("oriented tube product");
 const k4=qm(conj(k.slice(0,3).reduce(qm,unit)),qm(conj(before),after));
 if(!eq(k4,k[3]))throw Error("conditional fourth link");
 num+=2;
}
console.log(num+" exact oriented product and conditional lift identities");
