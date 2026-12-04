// Directed fixed-point replay. Pure gate ratio only; nonzero actual mark uses native sea theorem.
const S=10n**70n;
const lower=(n,d)=>n/d, upper=(n,d)=>(n+d-1n)/d;
const iv=(x)=>[BigInt(x)*S,BigInt(x)*S], add=(x,y)=>[x[0]+y[0],x[1]+y[1]], mul=(x,y)=>[lower(x[0]*y[0],S),upper(x[1]*y[1],S)];
const sc=(x,n,d=1n)=>[lower(x[0]*n,d),upper(x[1]*n,d)];
const div=(x,y)=>[lower(x[0]*S,y[1]),upper(x[1]*S,y[0])];
const logFactor=b=>{
 let L=iv(0);
 for(let j=0n;j<120n;j++){const d=(2n*j+1n)*b**(2n*j+1n);L=add(L,[lower(2n*S,d),upper(2n*S,d)]);}
 // tail < 4/b^241, geometric, b>=2.
 return add(L,[0n,upper(4n*S,b**241n)]);
};
const beta=sc(add(logFactor(3n),logFactor(2n)),8n);
function pair(j){
 const a=sc(beta,1n+4n*j), a2=mul(a,a), z=sc(beta,2n);
 const nmax=460,kmax=180, fn=[iv(1)], ek=[iv(1)], moment=[iv(1)];
 for(let n=1;n<=nmax+1;n++)fn.push(sc(mul(fn.at(-1),a2),1n,BigInt(n*(n+1))));
 for(let k=1;k<=kmax+1;k++)ek.push(sc(mul(ek.at(-1),z),1n,BigInt(k)));
 for(let m=1;m<=nmax+kmax;m++)moment.push(sc(moment.at(-1),BigInt(2*m+1),BigInt(2*m+4)));
 let value=iv(0), fs=iv(0), es=iv(0);
 for(let n=0;n<=nmax;n++){fs=add(fs,fn[n]);for(let k=0;k<=kmax;k++)value=add(value,mul(mul(fn[n],ek[k]),moment[n+k]));}
 for(let k=0;k<=kmax;k++)es=add(es,ek[k]);
 // Successive tail term ratios bounded by 1/2 for both dimensions.
 if(2n*a2[1]>S*BigInt((nmax+2)*(nmax+3))||2n*z[1]>S*BigInt(kmax+2))throw Error("tail ratio");
 const ft=sc(fn[nmax+1],2n), et=sc(ek[kmax+1],2n);
 const err=add(mul(ft,add(es,et)),mul(fs,et));
 return add(value,[0n,err[1]]);
}
const w=[0n,1n,2n].map(pair);
const r=div(mul(w[0],w[2]),mul(w[1],w[1]));
const dec=(a)=>Number(a)/Number(S);
console.log("flat original proposal pair second-moment ratio",r.map(dec));
if(10000n*r[0]<=83359n*S||10000n*r[1]>=83360n*S)throw Error("ratio interval");
const wmean=sc(div(w[1],w[0]),1n,36n**32n);
console.log("flat retained-proposal mean complement weight",wmean.map(dec));
if(100000n*wmean[0]<=2525n*S||100000n*wmean[1]>=2527n*S)throw Error("mean interval");
if(13n**2n*2525n**2n*73359n<=78n*100n**2n*100000n**2n/100n)throw Error("native removed vacuum variance floor");
console.log("two flat native partition ratio intervals certified using exact integer arithmetic");

